import re, glob

files = ['/home/sk2063/Math Project/LaTeX Project/MathNote/Deep Learning/contents/chapter-16.tex'] + \
        sorted(glob.glob('/home/sk2063/Math Project/LaTeX Project/MathNote/Deep Learning/contents/Chapter-16/section-*.tex'))
labels, refs = {}, []
for f in files:
    s = open(f, encoding='utf-8').read()
    for m in re.finditer(r'\\label\{([^}]+)\}', s):
        labels.setdefault(m.group(1), []).append(f.split('/')[-1])
    for m in re.finditer(r'\\(?:eq|c|C)ref\{([^}]+)\}', s):
        for lab in m.group(1).split(','):
            refs.append((lab.strip(), f.split('/')[-1]))
print('labels', len(labels), 'refs', len(refs))
missing = [(lab, f) for lab, f in refs if lab not in labels]
print('MISSING:')
for m in sorted(set(missing)):
    print(m)
dup = [l for l, fs in labels.items() if len(fs) > 1]
print('DUPLICATE LABELS:', dup)
# internal ref check: labels starting with ch16
ext = sorted({lab for lab, f in refs if lab not in labels})
print('EXTERNAL REFS:', len(ext))
for e in ext: print(' ', e)
