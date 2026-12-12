-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.QuantumChannels.YoeliGourDestructionSuperchannelRefutation

section

open scoped TensorProduct
open YoeliGour (MatrixMap)
open D5.S3.Quantum.Foundation.FiniteKrausChannel
open D5.S3.Quantum.QuantumChannels.EntanglementAssistedCommunicationValue (IsChannel)
open D5.S3.QuantumChannels

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

-- Both constructions transport the same tensor product through the matrix-unit bases.
private theorem kron_eq {A B C D : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [Fintype C] [DecidableEq C] [Fintype D]
    (φ : MatrixMap A B) (ψ : MatrixMap C D) :
    YoeliGour.kron φ ψ = PhyslibLeaf.MatrixMap.kron φ ψ := by
  apply LinearMap.ext
  intro X
  rfl

private theorem kronLift_eq {A B C D : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [Fintype C] [DecidableEq C] [Fintype D] :
    (YoeliGour.kronLift : MatrixMap A B ⊗[ℂ] MatrixMap C D →ₗ[ℂ] MatrixMap (A × C) (B × D)) =
      DalySuperchannelMinimalExtension.kronLift := by
  apply TensorProduct.ext'
  intro φ ψ
  calc
    YoeliGour.kronLift (φ ⊗ₜ[ℂ] ψ) = YoeliGour.kron φ ψ := rfl
    _ = PhyslibLeaf.MatrixMap.kron φ ψ := kron_eq φ ψ
    _ = DalySuperchannelMinimalExtension.kronLift (φ ⊗ₜ[ℂ] ψ) := rfl

private theorem cp_iff {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    (φ : MatrixMap A B) :
    YoeliGour.IsCP φ ↔ PhyslibLeaf.MatrixMap.IsCompletelyPositive φ := by
  unfold YoeliGour.IsCP PhyslibLeaf.MatrixMap.IsCompletelyPositive PhyslibLeaf.MatrixMap.IsPositive
  simp only [kron_eq]

private theorem channel_iff {a b : ℕ} (N : MatrixMap (Fin a) (Fin b)) :
    YoeliGour.IsChannel N ↔ IsChannel N := by
  simp only [YoeliGour.IsChannel, IsChannel, cp_iff]

private theorem destruction_iff {d : ℕ} (Δ : MatrixMap (Fin d) (Fin d)) :
    YoeliGour.IsDestruction Δ ↔ YoeliGourDestructionSuperchannelRefutation.IsDestruction Δ := by
  simp only [YoeliGour.IsDestruction, YoeliGourDestructionSuperchannelRefutation.IsDestruction,
    channel_iff]

private theorem superchannel_to_upstream {a b : ℕ}
    (Θ : MatrixMap (Fin a) (Fin b) →ₗ[ℂ] MatrixMap (Fin a) (Fin b))
    (hΘ : YoeliGour.IsQuantumSuperchannel Θ) :
    DalySuperchannelMinimalExtension.IsQuantumSuperchannel Θ := by
  obtain ⟨hCP, hExt, hTrace⟩ := hΘ
  refine ⟨?_, ?_, hTrace⟩
  · intro φ hφ
    exact (cp_iff _).mp (hCP φ ((cp_iff _).mpr hφ))
  · intro d r t ht
    rw [← kronLift_eq] at ht ⊢
    exact (cp_iff _).mp (hExt d r t ((cp_iff _).mpr ht))

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hTarget
  apply YoeliGourDestructionSuperchannelRefutation.result
  intro a ha b hb ΔA ΔB hA hB
  obtain ⟨Θ, hΘ, hIdem, hFix⟩ :=
    hTarget a ha b hb ΔA ΔB ((destruction_iff ΔA).mpr hA) ((destruction_iff ΔB).mpr hB)
  refine ⟨Θ, superchannel_to_upstream Θ hΘ, hIdem, ?_⟩
  intro N hN
  exact hFix N ((channel_iff N).mpr hN)

end
