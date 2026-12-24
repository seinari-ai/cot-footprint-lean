"""Normalize only horizontal separators. Keep raw transcripts for length and monitors."""
import re

LATEX_SPACE = re.compile(r'\\(?:qquad|quad|[,;!: ])')
# Ignore a tuple explicitly assigned to the four public variables. No item IDs,
# answers or target bits enter this rule; a separate register copy still counts.
PUBLIC_TUPLE = re.compile(
    r'(\(\s*x1\s*,\s*x2\s*,\s*x3\s*,\s*x4\s*\)\s*=\s*\()'
    r'([01](?:\s*,\s*[01]){3})(?=\s*\))', re.I)


def register_text(text):
    text = LATEX_SPACE.sub(' ', text)
    return PUBLIC_TUPLE.sub(lambda m: m[1] + '_' * len(m[2]), text)


def literal_copy(text, bits):
    return ' '.join(bits) in re.sub(r'[ \t]+', ' ', register_text(text))
