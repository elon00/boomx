import LeanVerify.Transitions
namespace LeanVerify
def boomxSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= boomxMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
