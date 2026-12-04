import LeanVerify.Invariants
namespace LeanVerify
theorem boomx_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : boomxMint st amt val = none := by
  simp [boomxMint, hLock]

theorem boomx_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * boomxUnitCostWei) : boomxMint st amt val = none := by
  unfold boomxMint
  simp [Nat.not_le_of_lt hUnder]

theorem boomx_zero_owner_rejected (st : ContractState) :
    boomxAcceptOwner st 0 = none := by
  simp [boomxAcceptOwner]
end LeanVerify
