import glob, re
files = ['/mnt/c/Users/32063/AppData/Local/Temp/dsh-work/ch16t-chapter-16.tex'] + sorted(glob.glob('/mnt/c/Users/32063/AppData/Local/Temp/dsh-work/ch16t-section-0*.tex'))
for f in files:
    s = open(f, encoding='utf-8').read()
    print('==', f.split('/')[-1], 'chars', len(s))
    for pat in ['。。', '，，', '的的', '了了', '。。', '；；', '（（', '））', '  ', '\t']:
        n = s.count(pat)
        if n:
            print('  pattern', repr(pat), n)
    # brace balance
    print('  braces', s.count('{'), s.count('}'), 'begin', s.count('\\begin{'), 'end', s.count('\\end{'))
