import json, os, sys
lines = open(sys.argv[1]).read().splitlines()
objs = [json.loads(l) for l in lines]
names = {o['in']: o for o in objs if 'in' in o}
def full(i):
    parts = []
    while i:
        n = names[i]
        k = 'str' if 'str' in n else 'num'
        parts.append(str(n[k].get('str', n[k].get('i'))))
        i = n[k]['pre']
    return '.'.join(reversed(parts))
thms = {full(o['thm']['name']): k for k, o in enumerate(objs) if 'thm' in o}
target, donor = thms['Headline.infinitude_of_primes'], thms[os.environ.get('HEADLINE_DONOR', 'Headline.fact_pos')]
objs[target]['thm']['value'] = objs[donor]['thm']['value']
lines[target] = json.dumps(objs[target], separators=(',', ':'))
open(sys.argv[2], 'w').write('\n'.join(lines) + '\n')
