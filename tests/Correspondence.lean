import BinaryResults

namespace Correspondence
open XG

def conflicting : Wire.Raw := (2,2,1,[[0,0],[0,0]],[false,true])
def diagonal : Wire.Raw := (2,2,2,[[0,1],[0,1]],[false,true])
def square : Wire.Raw := (2,4,2,[[0,0,1,1],[0,1,0,1]],[false,false,false,true])

#guard decide (BWH.Checks square [0,1,3,2])
#guard !decide (BWH.Checks square [0,1,2,3])
#guard !decide (BWH.Checks square [0,1,3,4])
#guard BWH.unsigned square == some [0,1,3,2]
#guard BWH.unsigned diagonal == none
#guard BWH.memberRaw conflicting
#guard !BWH.memberRaw diagonal
#guard BWH.memberCode (Encodable.encode conflicting)
#guard !BWH.memberCode (Encodable.encode diagonal)
#guard BWH.memberRaw (0,1,0,[],[true])
#guard !BWH.memberRaw (1,1,0,[[0]],[true])
#guard Support.decideRaw (conflicting,[true,false])
#guard Support.decideRaw (conflicting,[false,true])
#guard !Support.decideRaw (conflicting,[true,true])
#guard !Support.decideRaw (conflicting,[false,false])
#guard !Support.decideRaw (conflicting,[true])
#guard !Support.decideRaw ((1,1,1,[[1]],[true]),[false])
#guard Support.restrict (square,[true,false,true,false]) == (2,2,2,[[0,1],[0,0]],[false,false])

end Correspondence
