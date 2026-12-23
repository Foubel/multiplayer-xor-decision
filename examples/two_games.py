"""Check the two README tables by integer phase arithmetic and cancellation."""
from collections import Counter

target = (0, 1, 0, 0)
yes = ((0,0,1,1), (0,1,0,1), (0,1,1,0), (0,0,1,1))
no = (yes[0], yes[1], yes[0], yes[3])

def require(statement):
    if not statement:
        raise ValueError('example check failed')

for game in (yes,no):
    require(all(all(n%2 == 0 for n in Counter(player).values()) for player in game))
    require(sum(target)%2 == 1)

# In units of pi/2. On |000> and |111> the phase exponents have opposite signs.
for e,t in enumerate(target):
    phase = sum(player[e]*p for player,p in zip(yes, (-1,1,1,0), strict=True))
    require(all((sign*phase-2*t)%4 == 0 for sign in (-1,1)))
print('First game: perfect GHZ strategy, no perfect deterministic strategy.')

def cancels(xs):
    stack = []
    for x in xs:
        if stack and stack[-1] == x:
            stack.pop()
        else:
            stack.append(x)
    return not stack

word = (0,1,3,2)
require(sum(target[e] for e in word)%2 == 1)
require(all(cancels(player[e] for e in word) for player in no))
print('Second game: refutation',word)
