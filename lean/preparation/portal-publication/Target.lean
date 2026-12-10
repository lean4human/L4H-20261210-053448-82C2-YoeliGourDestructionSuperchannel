import Mathlib

open scoped TensorProduct ComplexOrder MatrixOrder

abbrev YoeliGour.MatrixMap (A B : Type*) :=
  Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ

open YoeliGour (MatrixMap)

/-- Convert the tensor basis of matrix units to matrix units indexed by pairs. -/
private noncomputable def YoeliGour.kronTransport (A B C D : Type*)
    [Fintype A] [DecidableEq A] [Fintype B] [Fintype C] [DecidableEq C] [Fintype D] :
    ((Matrix A A ℂ ⊗[ℂ] Matrix C C ℂ) →ₗ[ℂ] (Matrix B B ℂ ⊗[ℂ] Matrix D D ℂ)) →ₗ[ℂ]
      MatrixMap (A × C) (B × D) :=
  (Matrix.toLin (Matrix.stdBasis ℂ (A × C) (A × C))
    (Matrix.stdBasis ℂ (B × D) (B × D))).toLinearMap ∘ₗ
    (Matrix.reindexLinearEquiv ℂ ℂ (Equiv.prodProdProdComm B B D D)
      (Equiv.prodProdProdComm A A C C)).toLinearMap ∘ₗ
    (LinearMap.toMatrix
      (Module.Basis.tensorProduct (Matrix.stdBasis ℂ A A) (Matrix.stdBasis ℂ C C))
      (Module.Basis.tensorProduct (Matrix.stdBasis ℂ B B) (Matrix.stdBasis ℂ D D))).toLinearMap

noncomputable def YoeliGour.kron {A B C D : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [Fintype C] [DecidableEq C] [Fintype D]
    (φ : MatrixMap A B) (ψ : MatrixMap C D) : MatrixMap (A × C) (B × D) :=
  YoeliGour.kronTransport A B C D (TensorProduct.map φ ψ)

private noncomputable def YoeliGour.kronBilin {A B C D : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [Fintype C] [DecidableEq C] [Fintype D] :
    MatrixMap A B →ₗ[ℂ] MatrixMap C D →ₗ[ℂ] MatrixMap (A × C) (B × D) :=
  LinearMap.mk₂ ℂ YoeliGour.kron
    (fun φ₁ φ₂ ψ => by simp only [YoeliGour.kron, TensorProduct.map_add_left, map_add])
    (fun c φ ψ => by simp only [YoeliGour.kron, TensorProduct.map_smul_left, map_smul])
    (fun φ ψ₁ ψ₂ => by simp only [YoeliGour.kron, TensorProduct.map_add_right, map_add])
    (fun c φ ψ => by simp only [YoeliGour.kron, TensorProduct.map_smul_right, map_smul])

/-- Realize a tensor of matrix maps as a map on the composite systems. -/
noncomputable def YoeliGour.kronLift {A B C D : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [Fintype C] [DecidableEq C] [Fintype D] :
    MatrixMap A B ⊗[ℂ] MatrixMap C D →ₗ[ℂ] MatrixMap (A × C) (B × D) :=
  TensorProduct.lift YoeliGour.kronBilin

/-- Complete positivity tests positivity after tensoring with every auxiliary identity. -/
def YoeliGour.IsCP {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    (φ : MatrixMap A B) : Prop :=
  ∀ n : ℕ, ∀ ⦃X : Matrix (A × Fin n) (A × Fin n) ℂ⦄,
    X.PosSemidef →
      (YoeliGour.kron φ (LinearMap.id : MatrixMap (Fin n) (Fin n)) X).PosSemidef

def YoeliGour.IsChannel {a b : ℕ} (N : MatrixMap (Fin a) (Fin b)) : Prop :=
  YoeliGour.IsCP N ∧ ∀ X, (N X).trace = X.trace

def YoeliGour.IsDestruction {d : ℕ} (Δ : MatrixMap (Fin d) (Fin d)) : Prop :=
  YoeliGour.IsChannel Δ ∧ Δ.comp Δ = Δ ∧
    ∃ ρ : Matrix (Fin d) (Fin d) ℂ,
      ρ.PosDef ∧ Matrix.trace ρ = 1 ∧ Δ ρ = ρ

/-- A deterministic superchannel on the full space of linear maps. -/
def YoeliGour.IsQuantumSuperchannel {a b : ℕ}
    (Θ : MatrixMap (Fin a) (Fin b) →ₗ[ℂ] MatrixMap (Fin a) (Fin b)) : Prop :=
  (∀ φ : MatrixMap (Fin a) (Fin b), YoeliGour.IsCP φ → YoeliGour.IsCP (Θ φ)) ∧
  (∀ d r : ℕ, ∀ t : MatrixMap (Fin a) (Fin b) ⊗[ℂ] MatrixMap (Fin d) (Fin r),
    YoeliGour.IsCP (YoeliGour.kronLift t) →
      YoeliGour.IsCP (YoeliGour.kronLift (TensorProduct.map Θ LinearMap.id t))) ∧
  ∀ φ : MatrixMap (Fin a) (Fin b), (∀ X, (φ X).trace = X.trace) →
    ∀ X, (Θ φ X).trace = X.trace

/-- Yoeli and Gour, arXiv:2602.18323v1, Open directions, p. 5. -/
def wishpool_target_prop : Prop :=
  ∀ a : ℕ, 0 < a → ∀ b : ℕ, 0 < b →
    ∀ ΔA : MatrixMap (Fin a) (Fin a),
      ∀ ΔB : MatrixMap (Fin b) (Fin b),
        YoeliGour.IsDestruction ΔA → YoeliGour.IsDestruction ΔB →
          ∃ Θ : MatrixMap (Fin a) (Fin b) →ₗ[ℂ] MatrixMap (Fin a) (Fin b),
            YoeliGour.IsQuantumSuperchannel Θ ∧ Θ.comp Θ = Θ ∧
              ∀ N : MatrixMap (Fin a) (Fin b),
                YoeliGour.IsChannel N → (Θ N = N ↔ N.comp ΔA = ΔB.comp N)
