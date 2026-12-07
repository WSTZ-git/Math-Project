import glob, re
files = glob.glob('/home/sk2063/Math Project/LaTeX Project/MathNote/Deep Learning/contents/chapter-16.tex') + \
        glob.glob('/home/sk2063/Math Project/LaTeX Project/MathNote/Deep Learning/contents/Chapter-16/section-*.tex')
labels = set()
for f in files:
    labels |= set(re.findall(r'\\label\{([^}]+)\}', open(f, encoding='utf-8').read()))
need = ['definition:ch16-概率PCA', 'section:ch16-概率潜变量', 'chapter:ch16-连续潜变量',
        'subsection:ch16-四种生成模型', 'definition:ch16-证据下界', 'proposition:ch16-KL非负',
        'section:ch16-非线性潜变量模型', 'section:ch16-主成分分析',
        'definition:ch16-样本均值与协方差', 'definition:ch16-主成分']
for l in need:
    print('OK ' if l in labels else 'MISSING ', l)
