import LeanVerify.Correctness
namespace LeanVerify
def boomxInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (boomxMint boomxInit 2 (2 * boomxUnitCostWei)).isSome = true := by decide
example : boomxMint { boomxInit with locked := 2 } 1 boomxUnitCostWei = none := by decide
example : boomxAcceptOwner boomxInit 0 = none := by decide
end LeanVerify
