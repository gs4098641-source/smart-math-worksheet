# Author: Garima | Copyright (c) 2026
"""Smart Worksheet Maker  --  run with:  streamlit run app.py

Ek hi file. Sections:
  1. Settings            6. Progress (XP, history)
  2. Calculations        7. Login / password (hashing)
  3. Questions           8. Session (logout pe sab saaf)
  4. Storage (accounts)  9. Lessons
  5. Screens            10. App starts here
"""
import datetime
import functools
import hashlib
import hmac
import inspect
import json
import os
import random
import re
import secrets
import shutil
import threading
from pathlib import Path

import streamlit as st

st.set_page_config(page_title="Smart Worksheet Maker", page_icon="🧮")



# ======== 1. Settings (yahan se numbers badal sakti ho) ========
# ---------- Storage ----------
# Always next to the project files, no matter where `streamlit run` is started from.
ACCOUNTS_FILE = Path(
    os.environ.get("WORKSHEET_ACCOUNTS_FILE")
    or Path(__file__).resolve().parent / "accounts.json"
)
SCHEMA_VERSION = 2

# ---------- Classes, levels, operations ----------
MAX_NUMBER = {"Class 1": 100, "Class 2": 500, "Class 3": 1000, "Class 4": 1500, "Class 5": 10000}
LEVELS = {"Easy 🌱": "Easy", "Medium 🌿": "Medium", "Hard 🌳": "Hard"}
LEVEL_FACTOR = {"Easy": 0.25, "Medium": 0.6, "Hard": 1.0}
MUL_MAX = {"Easy": 5, "Medium": 7, "Hard": 10}     # biggest bottom number in x
DIV_MAX = {"Easy": 5, "Medium": 8, "Hard": 10}     # biggest divisor in /
MCQ_OPTIONS = {"Class 1": 3, "Class 2": 3, "Class 3": 4, "Class 4": 4, "Class 5": 4}

OPERATORS = ("+", "-", "×", "÷")
OPS = {"Add ➕": "+", "Minus ➖": "-", "Multiply ✖️": "×", "Division ➗": "÷", "Mix 🎲": "mix"}
OP_NAME = {"+": "Add ➕", "-": "Minus ➖", "×": "Multiply ✖️", "÷": "Division ➗"}
SYMBOL_TO_LABEL = {v: k for k, v in OPS.items() if v != "mix"}

# ---------- Quiz rules ----------
MAX_QUESTIONS = 20
LESSON_QUESTIONS = 5
PASS_PERCENT = 0.8
XP_PER_CORRECT = 10
HISTORY_LIMIT = 20
MAX_ANSWER_CHARS = 12
SEEN_LIMIT = 1000          # forget old questions after this many, to keep memory small

RANKS = [(600, "Maths Star 🌟"), (300, "Champion 🏆"), (100, "Explorer 🧭"), (0, "Rookie 🐣")]

# ---------- Account rules ----------
USERNAME_MIN = 3
USERNAME_MAX = 20
PASSWORD_MIN = 6
PASSWORD_MAX = 64

# ---------- Texts ----------
TIPS = {
    "+": "Start adding from the **ones** column, then tens, then hundreds. "
         "If a column adds up to 10 or more, write the ones digit and **carry** 1 to the next column.",
    "-": "Always keep the **bigger number on top**. Start from the ones column. "
         "If the top digit is smaller, **borrow** 1 from the next column.",
    "×": "Learn your **multiplication tables** well. Multiply each digit starting from the ones column, "
         "and add any carry to the next answer.",
    "÷": "Division is the **opposite of multiplication**. For 56 ÷ 8, ask: which number times 8 gives 56? "
         "8 × 7 = 56, so the answer is 7. Practise your tables!",
}

INTRO_YOUNG = {
    "+": "Adding means **putting things together**. 🍎 3 apples + 2 apples = 5 apples. Big numbers work the same way!",
    "-": "Subtracting means **taking away**. 🍪 You have 5 cookies and eat 2, so 3 are left!",
    "×": "Multiplying is **fast adding**. 3 × 4 means 4 + 4 + 4. Learn your tables and it gets easy! ⭐",
    "÷": "Dividing means **sharing equally**. 🍬 12 sweets shared by 3 friends gives 4 each.",
}
INTRO_OLD = {
    "+": "To add big numbers, write them in columns and add from right to left. Don't forget to carry!",
    "-": "To subtract, line up the columns and work from right to left. Borrow when the top digit is smaller.",
    "×": "Multiplication is repeated addition. Work digit by digit and keep track of the carry.",
    "÷": "Division splits a number into equal groups. It is the reverse of multiplication, so tables help a lot.",
}
INT_NAMES = ["ones", "tens", "hundreds", "thousands", "ten-thousands"]

# ======== 2. Calculations ========
class InvalidAnswer(ValueError):
    """The text typed by the student is not a usable number."""


_NUMBER = re.compile(r"[0-9]{1,9}(\.[0-9]{1,3})?")
TOLERANCE = 1e-6


def get_answer(a, b, op):
    """Correct answer for `a op b`. Division is exact (the generator never leaves a remainder)."""
    if op == "+":
        return round(a + b, 1)
    if op == "-":
        return a - b
    if op == "×":
        return a * b
    if op == "÷":
        if b == 0:
            raise ValueError("Cannot divide by zero")
        return a // b
    raise ValueError(f"Unknown operation: {op!r}")


def normalize_answer(text):
    """Validate what the student typed and return it cleaned (e.g. ' 1,200 ' -> '1200')."""
    if text is None:
        raise InvalidAnswer("Please type your answer first 🙂")
    clean = str(text).strip().replace(",", "")
    if not clean:
        raise InvalidAnswer("Your answer is empty. Please type a number 🙂")
    if not _NUMBER.fullmatch(clean):
        raise InvalidAnswer("Please type your answer using numbers only 🙂 (for example: 25 or 12.5)")
    return clean


def parse_answer(text):
    """Typed text -> float. Raises InvalidAnswer for empty or non-numeric input."""
    clean = normalize_answer(text)
    try:
        return float(clean)
    except ValueError as exc:                       # should not happen after the regex check
        raise InvalidAnswer("That does not look like a number 🙂") from exc


def is_correct(given, correct):
    """True if the typed/selected answer equals the correct one. Bad input counts as wrong."""
    try:
        return abs(parse_answer(given) - float(correct)) < TOLERANCE
    except (InvalidAnswer, TypeError, ValueError):
        return False


def score_quiz(questions, answers):
    """Check all answers and build a result summary.

    Missing answers (fewer answers than questions) are counted as wrong.
    """
    total = len(questions)
    right = 0
    wrong_list, total_by_op, wrong_by_op = [], {}, {}
    for i, (a, b, op) in enumerate(questions):
        given = answers[i] if i < len(answers) else ""
        correct = get_answer(a, b, op)
        total_by_op[op] = total_by_op.get(op, 0) + 1
        if is_correct(given, correct):
            right += 1
        else:
            wrong_by_op[op] = wrong_by_op.get(op, 0) + 1
            wrong_list.append({"number": i + 1, "a": a, "b": b, "op": op,
                               "given": str(given), "correct": correct})
    return {
        "total": total,
        "right": right,
        "wrong": total - right,
        "percent": right / total if total else 0.0,
        "xp": right * XP_PER_CORRECT,
        "wrong_list": wrong_list,
        "wrong_by_op": wrong_by_op,
        "total_by_op": total_by_op,
    }


def weakest_op(score):
    """Operation with the highest share of wrong answers, or None if everything was right."""
    if not score["wrong_by_op"]:
        return None
    return max(score["wrong_by_op"],
               key=lambda o: score["wrong_by_op"][o] / score["total_by_op"][o])


def rank_for(xp):
    for need, name in RANKS:
        if xp >= need:
            return name
    return RANKS[-1][1]


def accuracy(correct, answered):
    """Whole-number percentage, or None when nothing was answered yet."""
    if not answered:
        return None
    return round(100 * correct / answered)

# ======== 3. Questions ========
def validate_choice(class_no, level, op_name):
    if class_no not in MAX_NUMBER:
        raise ValueError(f"Unknown class: {class_no!r}")
    if level not in LEVEL_FACTOR:
        raise ValueError(f"Unknown level: {level!r}")
    if op_name not in OPS:
        raise ValueError(f"Unknown operation: {op_name!r}")


def limit_for(class_no, level):
    """Biggest number allowed in an addition/subtraction question."""
    return max(10, int(MAX_NUMBER[class_no] * LEVEL_FACTOR[level]))


def _tenths(rng, limit):
    """A decimal like 4.7 (never a whole number like 5.0), up to about limit/10."""
    while True:
        t = rng.randint(11, max(19, limit))
        if t % 10:
            return round(t / 10, 1)


def make_question(class_no, level, op_name, rng=None):
    """One (a, b, op) question.

    Rules that keep it suitable for the class:
      + : numbers up to the level limit (Class 3 sometimes uses decimals)
      - : always a > b, so the answer is positive
      x : product never goes above the class maximum, bottom number <= MUL_MAX
      / : exact division only (no remainder), divisor <= DIV_MAX, answer <= 10
    """
    validate_choice(class_no, level, op_name)
    rng = rng or random
    op = OPS[op_name]
    if op == "mix":
        op = rng.choice(OPERATORS)
    limit = limit_for(class_no, level)
    cap = MAX_NUMBER[class_no]

    if op == "+":
        if class_no == "Class 3" and rng.random() < 0.5:
            return _tenths(rng, limit), _tenths(rng, limit), "+"
        return rng.randint(1, limit), rng.randint(1, limit), "+"
    if op == "-":
        a = rng.randint(2, limit)
        return a, rng.randint(1, a - 1), "-"
    if op == "×":
        b = rng.randint(2, MUL_MAX[level])
        a_max = max(2, min(limit, cap // b))
        return rng.randint(2, a_max), b, "×"
    divisor = rng.randint(2, DIV_MAX[level])
    quotient_max = max(1, min(10, cap // divisor))
    return divisor * rng.randint(1, quotient_max), divisor, "÷"


def question_key(q):
    """Identity of a question. 3+5 and 5+3 count as the same question."""
    a, b, op = q
    if op in ("+", "×"):
        a, b = sorted((a, b))
    return a, b, op


def make_questions(class_no, level, op_name, n, seen=None, rng=None, max_attempts=500):
    """`n` questions with as little repetition as possible.

    1. Prefer questions not in this batch and not in `seen` (earlier quizzes).
    2. If the fresh ones run out, allow questions from `seen` but never repeat inside the batch.
    3. Only if the pool is truly tiny, allow repeats so we never get stuck.
    `seen` (a set) is updated in place.
    """
    validate_choice(class_no, level, op_name)
    if not isinstance(n, int) or isinstance(n, bool) or not 1 <= n <= MAX_QUESTIONS:
        raise ValueError(f"Number of questions must be between 1 and {MAX_QUESTIONS}")
    if seen is None:
        seen = set()
    if len(seen) > SEEN_LIMIT:
        seen.clear()

    batch, keys = [], set()
    for avoid_seen, avoid_batch in ((True, True), (False, True), (False, False)):
        attempts = 0
        while len(batch) < n and attempts < max_attempts:
            attempts += 1
            q = make_question(class_no, level, op_name, rng)
            key = question_key(q)
            if avoid_batch and key in keys:
                continue
            if avoid_seen and key in seen:
                continue
            batch.append(q)
            keys.add(key)
    seen.update(keys)
    return batch


def make_options(correct, class_no, rng=None):
    """Multiple-choice options: the correct answer plus believable wrong ones, shuffled."""
    rng = rng or random
    count = MCQ_OPTIONS[class_no]
    is_float = isinstance(correct, float)
    options = {correct}
    for _ in range(50):
        if len(options) >= count:
            break
        jump = rng.choice([1, 2, 3, 10])
        wrong = correct + rng.choice([-1, 1]) * (jump / 10 if is_float else jump)
        wrong = round(wrong, 1) if is_float else wrong
        if wrong >= 0:
            options.add(wrong)
    k = 1
    while len(options) < count:                      # safety net, always terminates
        options.add(round(correct + k / 10, 1) if is_float else correct + k)
        k += 1
    options = list(options)
    rng.shuffle(options)
    return options

# ======== 4. Storage: accounts.json safely ========
class StorageError(Exception):
    """The accounts file could not be read or written."""


class AccountExistsError(Exception):
    pass


class AccountNotFoundError(Exception):
    pass


_LOCK = threading.RLock()


def _resolve(path):
    return Path(path) if path is not None else Path(ACCOUNTS_FILE)


def _backup_path(path):
    return path.with_name(path.name + ".bak")


def _parse(path):
    """Return the students dict from `path`. ValueError = bad content, OSError = cannot read."""
    with open(path, "r", encoding="utf-8") as f:
        data = json.load(f)
    if (not isinstance(data, dict) or data.get("version") != SCHEMA_VERSION
            or not isinstance(data.get("students"), dict)):
        raise ValueError("Unknown accounts file format")
    return {name: rec for name, rec in data["students"].items() if isinstance(rec, dict)}


def _quarantine(path):
    stamp = datetime.datetime.now().strftime("%Y%m%d-%H%M%S")
    try:
        os.replace(path, path.with_name(f"{path.name}.corrupt-{stamp}"))
    except OSError:
        pass


def _write_unlocked(path, students, make_backup=True):
    payload = {"version": SCHEMA_VERSION, "students": students}
    tmp = path.with_name(path.name + ".tmp")
    try:
        path.parent.mkdir(parents=True, exist_ok=True)
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(payload, f, ensure_ascii=False, indent=2)
            f.flush()
            os.fsync(f.fileno())
        if make_backup and path.exists():
            shutil.copyfile(path, _backup_path(path))
        os.replace(tmp, path)
    except (OSError, TypeError, ValueError) as exc:
        try:
            tmp.unlink()
        except OSError:
            pass
        raise StorageError(f"Could not save accounts: {exc}") from exc


def _load_unlocked(path):
    backup = _backup_path(path)
    if path.exists():
        try:
            return _parse(path)
        except ValueError:                       # corrupted or wrong format: keep a copy, move on
            _quarantine(path)
        except OSError as exc:                   # e.g. permissions: do NOT touch the file
            raise StorageError(f"Could not read accounts: {exc}") from exc
    if backup.exists():
        try:
            students = _parse(backup)
        except (ValueError, OSError):
            return {}
        _write_unlocked(path, students, make_backup=False)    # restore main file
        return students
    return {}


# ---------- public API ----------
def load_accounts(path=None):
    """All students as {username: record}. Missing file -> {}. Corrupted file -> backup or {}."""
    with _LOCK:
        return _load_unlocked(_resolve(path))


def get_account(username, path=None):
    """One student's record, or None."""
    return load_accounts(path).get(username)


def create_account(username, record, path=None):
    """Add a new student. Raises AccountExistsError if the username is taken."""
    path = _resolve(path)
    with _LOCK:
        students = _load_unlocked(path)
        if username in students:
            raise AccountExistsError(username)
        students[username] = record
        _write_unlocked(path, students)


def update_account(username, updater, path=None):
    """Run `updater(record)` on ONE student's record and save. Other students are untouched."""
    path = _resolve(path)
    with _LOCK:
        students = _load_unlocked(path)
        record = students.get(username)
        if record is None:
            raise AccountNotFoundError(username)
        updater(record)
        _write_unlocked(path, students)
        return record

# ======== 6. Progress ========
def new_progress():
    return {"xp": 0, "answered": 0, "correct": 0, "quizzes": 0, "ops": {}, "history": []}


def _int(value, default=0):
    try:
        return max(0, int(value))
    except (TypeError, ValueError, OverflowError):
        return default


def normalize_progress(raw):
    """Turn whatever is stored (possibly damaged or incomplete) into a clean progress dict."""
    if not isinstance(raw, dict):
        return new_progress()
    progress = new_progress()
    for key in ("xp", "answered", "correct", "quizzes"):
        progress[key] = _int(raw.get(key))
    progress["correct"] = min(progress["correct"], progress["answered"])

    ops = raw.get("ops")
    if isinstance(ops, dict):
        for op, pair in ops.items():
            if op in OPERATORS and isinstance(pair, (list, tuple)) and len(pair) == 2:
                total = _int(pair[1])
                progress["ops"][op] = [min(_int(pair[0]), total), total]

    history = raw.get("history")
    if isinstance(history, list):
        for item in history:
            if isinstance(item, dict) and "time" in item:
                total = _int(item.get("total"))
                progress["history"].append({"time": str(item["time"]),
                                            "right": min(_int(item.get("right")), total),
                                            "total": total})
    progress["history"] = progress["history"][-HISTORY_LIMIT:]
    return progress


def apply_result(progress, score, now=None):
    """Add one finished quiz (from calculations.score_quiz) to a clean progress dict."""
    now = now or datetime.datetime.now()
    progress["answered"] += score["total"]
    progress["correct"] += score["right"]
    progress["xp"] += score["xp"]
    progress["quizzes"] += 1
    for op, total in score["total_by_op"].items():
        wrong = score["wrong_by_op"].get(op, 0)
        entry = progress["ops"].setdefault(op, [0, 0])
        entry[0] += total - wrong
        entry[1] += total
    progress["history"].append({"time": now.strftime("%d %b %H:%M"),
                                "right": score["right"], "total": score["total"]})
    progress["history"] = progress["history"][-HISTORY_LIMIT:]
    return progress


def record_quiz(username, score, path=None):
    """Save a finished quiz to this student's record only."""
    def updater(record):
        record["progress"] = apply_result(normalize_progress(record.get("progress")), score)
    update_account(username, updater, path)

# ======== 7. Login / password ========
class ValidationError(ValueError):
    """Empty or invalid username/password/class. The message is safe to show to the student."""


class AuthError(Exception):
    """Login failed. The message is safe to show to the student."""


ALGORITHM = "pbkdf2_sha256"
PBKDF2_ITERATIONS = 600_000          # tests lower this to run fast
_MAX_ITERATIONS = 5_000_000          # refuse absurd values from a tampered file
_USERNAME_RE = re.compile(r"[a-z][a-z0-9_]*")
LOGIN_FAILED = "Wrong username or password. Please try again 🙂"


# ---------- validation ----------
def normalize_username(username):
    return "" if username is None else str(username).strip().lower()


def validate_username(username):
    """Return the cleaned (lower-case) username or raise ValidationError."""
    name = normalize_username(username)
    if not name:
        raise ValidationError("Please enter a username.")
    if not USERNAME_MIN <= len(name) <= USERNAME_MAX:
        raise ValidationError(f"Username must be {USERNAME_MIN} to {USERNAME_MAX} characters long.")
    if not _USERNAME_RE.fullmatch(name):
        raise ValidationError("Username can have only letters, numbers and underscore (_), "
                              "and must start with a letter.")
    return name


def validate_password(password, username=None):
    if not isinstance(password, str) or password == "":
        raise ValidationError("Please enter a password.")
    if password.strip() == "":
        raise ValidationError("Password cannot be only spaces.")
    if len(password) < PASSWORD_MIN:
        raise ValidationError(f"Password must be at least {PASSWORD_MIN} characters long.")
    if len(password) > PASSWORD_MAX:
        raise ValidationError(f"Password can be at most {PASSWORD_MAX} characters long.")
    if username and password.strip().lower() == username:
        raise ValidationError("Password must be different from your username.")
    return password


# ---------- hashing ----------
def hash_password(password, iterations=None):
    iterations = iterations or PBKDF2_ITERATIONS
    salt = secrets.token_bytes(16)
    digest = hashlib.pbkdf2_hmac("sha256", password.encode("utf-8"), salt, iterations)
    return f"{ALGORITHM}${iterations}${salt.hex()}${digest.hex()}"


def verify_password(password, stored):
    """True only if `password` matches the stored hash. Damaged hashes simply return False."""
    try:
        algo, iterations, salt_hex, hash_hex = stored.split("$")
        iterations = int(iterations)
        if algo != ALGORITHM or not 0 < iterations <= _MAX_ITERATIONS:
            return False
        expected = bytes.fromhex(hash_hex)
        digest = hashlib.pbkdf2_hmac("sha256", password.encode("utf-8"),
                                     bytes.fromhex(salt_hex), iterations)
    except (AttributeError, ValueError, TypeError):
        return False
    return hmac.compare_digest(digest, expected)


@functools.lru_cache(maxsize=1)
def _dummy_hash():
    return hash_password("not-a-real-password")


# ---------- register / login ----------
def register_user(username, password, confirm_password, class_no, path=None):
    """Create a new student. Returns the cleaned username. Raises ValidationError / StorageError."""
    name = validate_username(username)
    validate_password(password, name)
    if password != confirm_password:
        raise ValidationError("The two passwords do not match.")
    if class_no not in MAX_NUMBER:
        raise ValidationError("Please choose your class.")
    record = {
        "username": name,
        "class_no": class_no,
        "created": datetime.datetime.now().strftime("%d %b %Y"),
        "password_hash": hash_password(password),
        "progress": new_progress(),
    }
    try:
        create_account(name, record, path)
    except AccountExistsError as exc:
        raise ValidationError("That username is already taken. Please choose another one.") from exc
    return name


def authenticate(username, password, path=None):
    """Check username + password. Returns {"username", "class_no"} or raises.

    A wrong username and a wrong password give the same message, so nobody can use the
    login screen to find out which usernames exist.
    """
    name = normalize_username(username)
    if not name:
        raise ValidationError("Please enter your username.")
    if not isinstance(password, str) or password == "":
        raise ValidationError("Please enter your password.")

    account = get_account(name, path)
    stored = account.get("password_hash") if account else None
    if not isinstance(stored, str):
        verify_password(password, _dummy_hash())       # keep timing similar
        raise AuthError(LOGIN_FAILED)
    if not verify_password(password, stored):
        raise AuthError(LOGIN_FAILED)
    if account.get("class_no") not in MAX_NUMBER:
        raise AuthError("This account has a problem. Please ask your teacher for help.")
    return {"username": name, "class_no": account["class_no"]}

# ======== 8. Session ========
def _state(state=None):
    return state if state is not None else st.session_state


def default_state():
    return {
        "step": "welcome",
        "username": None, "class_no": None, "level": None, "op_name": None,
        "n": 10, "mode": "type", "test_mode": False,
        "questions": [], "options": [], "current": 0, "answers": [], "seen": set(),
        "logged": False,
        "lesson_op": None, "lesson_nums": None, "lesson_try": None, "lesson_small": None,
        "lesson_shown": 1, "lesson_ready": False, "lesson_msg": None, "lesson_id": 0,
    }


def init_session(state=None):
    """Make sure every setting exists (does not overwrite existing values)."""
    s = _state(state)
    for key, value in default_state().items():
        if key not in s:
            s[key] = value


def reset_session(state=None, flash=None):
    """Wipe everything, back to the welcome screen. `flash` is a message for that screen."""
    s = _state(state)
    s.clear()
    init_session(s)
    if flash:
        s["flash"] = flash


def login_session(username, class_no, state=None):
    reset_session(state)                 # nothing from a previous student survives
    s = _state(state)
    s["username"] = username
    s["class_no"] = class_no
    s["step"] = "home"


def logout_session(state=None):
    reset_session(state)


def is_logged_in(state=None):
    return bool(_state(state).get("username"))

# ======== 9. Lessons ========
def pname(p):
    return INT_NAMES[p] if p < len(INT_NAMES) else f"place {p + 1}"


def lesson_numbers(op, class_no, rng=None):
    rng = rng or random
    limit = limit_for(class_no, "Easy")
    lo = max(1, limit // 10)
    if op == "+":
        return rng.randint(lo, limit), rng.randint(lo, limit)
    if op == "-":
        a, b = sorted([rng.randint(lo, limit) for _ in range(2)], reverse=True)
        return (a + 1 if a == b else a), b
    if op == "×":
        return rng.randint(lo, limit), rng.randint(2, 5)
    d = rng.randint(2, 5)
    return d * rng.randint(1, 10), d


def small_numbers(op, rng=None):
    rng = rng or random
    if op == "+":
        return rng.randint(2, 6), rng.randint(2, 5)
    if op == "-":
        x = rng.randint(5, 9)
        return x, rng.randint(1, x - 2)
    if op == "×":
        return rng.randint(2, 5), rng.randint(2, 4)
    d = rng.randint(2, 4)
    return d * rng.randint(2, 5), d


def objs(emoji, count, start=0, cls=""):
    out = ""
    for i in range(count):
        d = (start + i) * 0.12
        out += f'<span class="obj {cls}" style="animation-delay:{d:.2f}s,{d + 0.6:.2f}s">{emoji}</span>'
    return out


def visual_html(op, x, y):
    emoji = {"+": "🍎", "-": "🍪", "×": "⭐", "÷": "🍬"}[op]
    if op == "+":
        body = (f'<div class="row">{objs(emoji, x)}<span class="sign">+</span>'
                f'{objs("🍌", y, x)}<span class="sign">=</span><span class="sign">{x + y}</span></div>')
        say = f"Put them together! {x} + {y} = {x + y}"
    elif op == "-":
        body = (f'<div class="row">{objs(emoji, x - y)}{objs(emoji, y, x - y, "gone")}'
                f'<span class="sign">=</span><span class="sign">{x - y}</span></div>')
        say = f"{x} {emoji} and {y} are taken away. {x - y} are left!"
    elif op == "×":
        boxes = "".join(f'<span class="box">{objs(emoji, x, g * x)}</span>' for g in range(y))
        body = f'<div class="row">{boxes}</div>'
        say = f"{y} groups of {x} make {x * y}. So {x} × {y} = {x * y}"
    else:
        d, q = y, x // y
        boxes = "".join(f'<span class="box">{objs(emoji, q, g * q)}</span>' for g in range(d))
        body = f'<div class="row">{boxes}</div>'
        say = f"{x} shared equally in {d} boxes gives {q} in each box. {x} ÷ {d} = {q}"
    return f'{body}<div><span class="mascot">🐻</span><span class="bubble">{say}</span></div>'


def col_steps(a, b, op):
    sa, sb = str(a), str(b)
    n = max(len(sa), len(sb))
    sa, sb = sa.zfill(n), sb.zfill(n)
    steps = ["Write the numbers one under the other: ones under ones, tens under tens."]
    carry = 0
    for p in range(n):
        i = n - 1 - p
        da, db = int(sa[i]), int(sb[i])
        if op == "+":
            t = da + db + carry
            line = f"**{pname(p)}:** {da} + {db}" + (f" + {carry} (carry)" if carry else "") + f" = {t}"
            line += f" → write {t % 10}, carry {t // 10}" if t >= 10 else f" → write {t}"
            carry = t // 10
        else:
            top = da - carry
            note = " − 1 (lent)" if carry else ""
            if top < db:
                top += 10
                line = f"**{pname(p)}:** {da}{note} is smaller than {db} → borrow 1 → {top} − {db} = {top - db}"
                carry = 1
            else:
                line = f"**{pname(p)}:** {da}{note} − {db} = {top - db}"
                carry = 0
        steps.append(line)
    if op == "+" and carry:
        steps.append(f"Write the last carry **{carry}** in front.")
    return steps


def mul_steps(a, b):
    steps = [f"Multiply every digit of {a} by **{b}**, starting from the right. Remember the carry!"]
    carry = 0
    for p, ch in enumerate(str(a)[::-1]):
        d = int(ch)
        t = d * b + carry
        line = f"**{pname(p)}:** {d} × {b}" + (f" + {carry} (carry)" if carry else "") + f" = {t}"
        line += f" → write {t % 10}, carry {t // 10}" if t >= 10 else f" → write {t}"
        carry = t // 10
        steps.append(line)
    if carry:
        steps.append(f"Write the last carry **{carry}** in front.")
    return steps


def div_steps(a, b):
    ans = a // b
    steps = [f"Division is the **opposite of multiplication**. {a} ÷ {b} asks: {b} × ? = {a}"]
    steps.append(f"Count up in the table of {b}: " + ", ".join(f"{b}×{k}={b * k}" for k in range(1, ans + 1)))
    steps.append(f"We reach {a} at {b} × {ans}, so {a} ÷ {b} = **{ans}**")
    return steps


def lesson_steps(a, b, op):
    if op in ("+", "-"):
        steps = col_steps(a, b, op)
    elif op == "×":
        steps = mul_steps(a, b)
    else:
        steps = div_steps(a, b)
    return steps + [f"✅ Final answer: **{get_answer(a, b, op)}**"]

# ======== 5. Screens ========


def _full_width():
    """Works on old and new Streamlit (use_container_width was replaced by width='stretch')."""
    try:
        params = inspect.signature(st.button).parameters
    except (TypeError, ValueError):
        params = {}
    return {"width": "stretch"} if "width" in params else {"use_container_width": True}


FULL = _full_width()
SAVE_ERROR = "Sorry, something went wrong while saving. Please try again 🙏"


def _md(text):
    """Escape characters that Markdown would treat as formatting (usernames can contain _)."""
    return str(text).replace("_", "\\_")


def go(step):
    st.session_state.step = step
    st.rerun()


def back_button(to):
    if st.button("⬅️ Wapas", key=f"back_{to}"):
        go(to)


def show_question(a, b, op, class_no):
    if op in ("+", "-") and class_no in ("Class 1", "Class 2"):
        w = max(len(str(a)), len(str(b))) + 2
        st.code(f"{a:>{w}}\n{op} {b:>{w - 2}}\n{'-' * w}", language=None)
    else:
        st.markdown(f"## {a} {op} {b} = ?")


def start_quiz(op_name=None, n=None, test=False):
    """Build a new quiz. Returns True on success, False (with an error shown) otherwise."""
    s = st.session_state
    try:
        questions = make_questions(s.class_no, s.level, op_name or s.op_name, n or s.n, seen=s.seen)
        options = [make_options(get_answer(a, b, op), s.class_no) for a, b, op in questions]
    except ValueError as exc:
        st.error(f"Could not make the questions: {exc}")
        return False
    s.test_mode = test
    s.questions, s.options = questions, options
    s.current, s.answers = 0, []
    s.logged = False
    s.step = "quiz"
    return True


def start_lesson(op):
    s = st.session_state
    s.lesson_op = op
    new_lesson_example()
    s.step = "lesson"


def new_lesson_example():
    s = st.session_state
    s.lesson_nums = lesson_numbers(s.lesson_op, s.class_no)
    s.lesson_try = lesson_numbers(s.lesson_op, s.class_no)
    s.lesson_small = small_numbers(s.lesson_op)
    s.lesson_shown = 1
    s.lesson_ready = False
    s.lesson_msg = None
    s.lesson_id += 1


# ---------- Welcome: register / login ----------
def render_welcome():
    s = st.session_state
    flash = s.pop("flash", None)
    if flash:
        st.warning(flash)

    tab_reg, tab_login = st.tabs(["🆕 Register", "🔑 Login"])

    with tab_reg:
        with st.form("register_form"):
            username = st.text_input("Username ✏️", key="reg_username", max_chars=USERNAME_MAX,
                                     help="Letters, numbers and _ only. Must start with a letter.")
            password = st.text_input("Password 🔒", type="password", key="reg_password",
                                     max_chars=PASSWORD_MAX,
                                     help=f"At least {PASSWORD_MIN} characters.")
            confirm = st.text_input("Confirm password 🔒", type="password", key="reg_confirm",
                                    max_chars=PASSWORD_MAX)
            class_no = st.selectbox("Your class 🎒", list(MAX_NUMBER), key="reg_class")
            submitted = st.form_submit_button("Create my account 🚀", **FULL)
        if submitted:
            try:
                name = register_user(username, password, confirm, class_no)
            except ValidationError as exc:
                st.error(str(exc))
            except StorageError:
                st.error(SAVE_ERROR)
            else:
                login_session(name, class_no)
                st.rerun()

    with tab_login:
        with st.form("login_form"):
            username = st.text_input("Username", key="login_username", max_chars=USERNAME_MAX)
            password = st.text_input("Password", type="password", key="login_password",
                                     max_chars=PASSWORD_MAX)
            submitted = st.form_submit_button("Let's go ▶️", **FULL)
        if submitted:
            try:
                acc = authenticate(username, password)
            except (ValidationError, AuthError) as exc:
                st.error(str(exc))
            except StorageError:
                st.error("Sorry, we could not read the accounts right now. Please try again 🙏")
            else:
                login_session(acc["username"], acc["class_no"])
                st.rerun()


# ---------- Home: this student's progress ----------
def render_home():
    s = st.session_state
    try:
        acc = get_account(s.username)
    except StorageError:
        st.error("Sorry, we could not load your progress right now. Please try again 🙏")
        if st.button("Try again 🔄", **FULL):
            st.rerun()
        return
    if acc is None:
        reset_session(flash="We could not find your account. Please log in again.")
        st.rerun()
        return

    prog = normalize_progress(acc.get("progress"))
    st.markdown(f"### 👋 Hi {_md(s.username)}! • {s.class_no}")
    m1, m2, m3 = st.columns(3)
    m1.metric("🏅 XP", prog["xp"])
    m2.metric("📝 Quizzes", prog["quizzes"])
    acc_pct = accuracy(prog["correct"], prog["answered"])
    m3.metric("🎯 Accuracy", f"{acc_pct}%" if acc_pct is not None else "-")
    st.info(f"Rank: {rank_for(prog['xp'])}")

    if st.button("Start practice ▶️", **FULL):      # upar rakha hai, scroll nahi karna padega
        go("level")

    if prog["ops"]:
        st.markdown("#### My progress by topic")
        for op, (right, total) in prog["ops"].items():
            if total > 0:
                st.write(f"{OP_NAME[op]}: {right}/{total} correct")
                st.progress(right / total)

    if prog["history"]:
        with st.expander("My last quizzes"):
            last = prog["history"][::-1][:5]
            st.table({"When": [h["time"] for h in last],
                      "Score": [f"{h['right']}/{h['total']}" for h in last]})

    if st.button("Log out 🚪", key="logout_home", **FULL):
        logout_session()
        st.rerun()


# ---------- Setup screens ----------
def render_level():
    s = st.session_state
    st.subheader("Step 1: Level chuno 🎯")
    cols = st.columns(3)
    for col, (label, lvl) in zip(cols, LEVELS.items()):
        if col.button(label, **FULL):
            s.level = lvl
            go("op")
    back_button("home")


def render_op():
    s = st.session_state
    st.subheader("Step 2: Kaunsa maths chahiye? 🔢")
    cols = st.columns(2)
    for i, name in enumerate(OPS):
        if cols[i % 2].button(name, key=f"op_{i}", **FULL):
            s.op_name = name
            go("mode")
    back_button("level")


def render_mode():
    s = st.session_state
    st.subheader("How do you want to answer? ✍️")
    c1, c2 = st.columns(2)
    if c1.button("Type my answer ✍️", **FULL):
        s.mode = "type"
        go("count")
    if c2.button("Choose from options 🔘", **FULL):
        s.mode = "mcq"
        go("count")
    back_button("op")


def render_count():
    s = st.session_state
    st.subheader("Step 3: Kitne questions karne hain? 📝")
    n = st.slider(f"Questions (max {MAX_QUESTIONS})", 1, MAX_QUESTIONS, 10)
    if st.button("Shuru karo 🚀", **FULL):
        s.n = n
        if start_quiz():
            st.rerun()
    back_button("mode")


# ---------- Quiz ----------
def _submit_answer(text):
    s = st.session_state
    del s.answers[s.current:]            # a double click can never shift the answers
    s.answers.append(text)
    if s.current < len(s.questions) - 1:
        s.current += 1
    else:
        s.step = "result"
    st.rerun()


def render_quiz():
    s = st.session_state
    total = len(s.questions)
    if total == 0 or not 0 <= s.current < total:
        go("home")
        return
    cur = s.current
    st.progress(cur / total)
    st.subheader(f"{'📝 Test' if s.test_mode else 'Question'} {cur + 1} / {total}")
    a, b, op = s.questions[cur]
    show_question(a, b, op, s.class_no)

    if s.mode == "mcq":
        st.write("Choose the right answer 👇")
        cols = st.columns(2)
        for j, opt in enumerate(s.options[cur]):
            if cols[j % 2].button(str(opt), key=f"opt_{cur}_{j}", **FULL):
                _submit_answer(str(opt))
    else:
        with st.form(key=f"form_{cur}"):
            ans = st.text_input("Tumhara answer:", key=f"ans_{cur}", max_chars=MAX_ANSWER_CHARS)
            label = "Agla ➡️" if cur < total - 1 else "Khatam karo ✅"
            go_next = st.form_submit_button(label, **FULL)
        if go_next:
            try:
                clean = normalize_answer(ans)
            except InvalidAnswer as exc:
                st.error(str(exc))
            else:
                _submit_answer(clean)


# ---------- Result ----------
def render_result():
    s = st.session_state
    score = score_quiz(s.questions, s.answers)
    total, right = score["total"], score["right"]
    if total == 0:
        go("home")
        return

    if not s.logged and s.username:               # save progress only once per quiz
        try:
            record_quiz(s.username, score)
            s.logged = True
        except (StorageError, AccountNotFoundError):
            st.warning("We could not save your progress this time, but your result is shown below.")

    st.subheader("Result 🏆")
    c1, c2 = st.columns(2)
    c1.metric("Sahi ✅", right)
    c2.metric("Galat ❌", score["wrong"])
    st.progress(right / total)
    st.caption(f"🏅 +{score['xp']} XP")

    if right == total:
        st.success("Shabaash! Sab sahi! 🌟")
        st.balloons()
    elif score["percent"] >= 0.6:
        st.info("Bahut achha! Thodi aur practice se full marks 💪")
    else:
        st.warning("Koi baat nahi, practice se pakka aa jaayega 🙂")

    if s.test_mode:
        if score["percent"] >= PASS_PERCENT:
            st.success("Topic mastered! 🏅 Great job!")
            st.balloons()
        else:
            st.warning("Almost there! Let's learn it once more with a new example 💪")
            if st.button("Learn again 💡", **FULL):
                start_lesson(s.lesson_op)
                st.rerun()

    weakest = weakest_op(score)
    if weakest:
        st.markdown(f"### Sabse zyada galti: {OP_NAME[weakest]}")
        st.info(TIPS[weakest])
        if not s.test_mode and st.button("Let's learn this topic 💡", **FULL):
            start_lesson(weakest)
            st.rerun()
        with st.expander("Galat questions dekho"):
            for w in score["wrong_list"]:
                st.write(f"**Q{w['number']}:** {w['a']} {w['op']} {w['b']}  →  "
                         f"Tumhara: {w['given'] or 'khali'}  |  Sahi: **{w['correct']}**")

    d1, d2 = st.columns(2)
    if d1.button("Naye questions 🔄", **FULL):
        if start_quiz():
            st.rerun()
    if d2.button("Home 🏠", **FULL):
        go("home")


# ---------- Lesson ----------
def render_lesson():
    s = st.session_state
    op = s.lesson_op
    if op not in OPERATORS or not s.lesson_nums:
        go("home")
        return
    st.subheader(f"💡 Let's learn: {OP_NAME[op]}")
    intro = INTRO_YOUNG if s.class_no in ("Class 1", "Class 2") else INTRO_OLD
    st.info(intro[op])

    st.markdown("#### 👀 Picture it")
    sx, sy = s.lesson_small
    st.markdown(visual_html(op, sx, sy), unsafe_allow_html=True)

    st.markdown("#### 🧮 Now with bigger numbers")
    a, b = s.lesson_nums
    show_question(a, b, op, s.class_no)
    steps = lesson_steps(a, b, op)
    for i, text in enumerate(steps[:s.lesson_shown]):
        st.success(f"Step {i + 1}: {text}")

    if s.lesson_shown < len(steps):
        if st.button("Next step ▶️", **FULL):
            s.lesson_shown += 1
            st.rerun()
    else:
        st.markdown("### ✍️ Your turn!")
        ta, tb = s.lesson_try
        show_question(ta, tb, op, s.class_no)
        with st.form("try_form"):
            tans = st.text_input("Your answer:", key=f"try_{s.lesson_id}", max_chars=MAX_ANSWER_CHARS)
            check = st.form_submit_button("Check ✅", **FULL)
        if check:
            try:
                value = parse_answer(tans)
            except InvalidAnswer as exc:
                s.lesson_msg = ("bad", str(exc))
            else:
                if abs(value - get_answer(ta, tb, op)) < 1e-6:
                    s.lesson_ready = True
                    s.lesson_msg = ("ok", "Super! You got it! 🌟")
                else:
                    s.lesson_msg = ("bad", "Not yet! Look at the steps above and try again 💪")
            st.rerun()
        if s.lesson_msg:
            (st.success if s.lesson_msg[0] == "ok" else st.error)(s.lesson_msg[1])
        if s.lesson_ready:
            if st.button("Start the test 📝", **FULL):
                if start_quiz(SYMBOL_TO_LABEL[op], LESSON_QUESTIONS, True):
                    st.rerun()
        elif st.button("Skip practice ⏭️", **FULL):
            s.lesson_ready = True
            st.rerun()

    if st.button("Show another example 🔄", **FULL):
        new_lesson_example()
        st.rerun()


SCREENS = {
    "welcome": render_welcome,
    "home": render_home,
    "level": render_level,
    "op": render_op,
    "mode": render_mode,
    "count": render_count,
    "quiz": render_quiz,
    "result": render_result,
    "lesson": render_lesson,
}

# ======== Styles ========
CSS = """<style>
div.stButton > button { height: 3em; font-size: 1.1rem; border-radius: 12px; }
@keyframes bounce {0%,100%{transform:translateY(0)} 50%{transform:translateY(-14px)}}
@keyframes pop {0%{transform:scale(0);opacity:0} 100%{transform:scale(1);opacity:1}}
@keyframes wiggle {0%,100%{transform:rotate(-8deg)} 50%{transform:rotate(8deg)}}
.row{display:flex;flex-wrap:wrap;gap:6px;align-items:center;margin:6px 0;}
.obj{font-size:2rem;display:inline-block;animation:pop .6s backwards, bounce 1.2s ease-in-out .6s infinite;}
.gone{opacity:.25;filter:grayscale(1);}
.box{border:3px dashed #888;border-radius:14px;padding:8px;margin:4px;display:inline-flex;flex-wrap:wrap;gap:4px;}
.sign{font-size:2rem;font-weight:700;margin:0 8px;}
.mascot{font-size:3rem;display:inline-block;animation:wiggle 1s ease-in-out infinite;}
.bubble{display:inline-block;background:#fff3cd;color:#333;border-radius:14px;padding:8px 14px;margin-left:8px;font-weight:600;}
</style>"""


# ========== 10. App starts here ==========
st.markdown(CSS, unsafe_allow_html=True)
init_session()
s = st.session_state

# Welcome ke alawa har screen ke liye login zaroori hai.
if s.step not in SCREENS or (s.step != "welcome" and not is_logged_in()):
    reset_session(flash="Please log in first 🙂")
    st.rerun()

st.markdown("<h1 style='text-align:center'>🧮 Smart Worksheet Maker</h1>", unsafe_allow_html=True)

if is_logged_in():
    with st.sidebar:
        st.write(f"Logged in as **{s.username.replace('_', chr(92) + '_')}**")
        if st.button("Log out 🚪", key="logout_sidebar"):
            logout_session()
            st.rerun()
    if s.class_no and s.step not in ("home", "result"):
        st.caption(" • ".join(x for x in [s.username, s.class_no, s.level, s.op_name] if x))

SCREENS[s.step]()