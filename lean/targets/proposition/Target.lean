import Mathlib

/- Definitions adapted from TrureTuring (Apache-2.0),
   D5/S3/Quantum/Magic/ThreeQubitStabilizerPolarEscape.lean and
   D5/S3/Quantum/Magic/RenyiBoundaryMagicAdditivityRefutation.lean at
   0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5. -/

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

abbrev BoundaryRenyiMagic.Bits (n : ℕ) := Fin n → Fin 2
abbrev BoundaryRenyiMagic.Op (n : ℕ) :=
  Matrix (BoundaryRenyiMagic.Bits n) (BoundaryRenyiMagic.Bits n) ℂ

/-- A density matrix on `n` qubits. -/
def BoundaryRenyiMagic.IsState {n : ℕ} (ρ : BoundaryRenyiMagic.Op n) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

noncomputable def BoundaryRenyiMagic.realTrace {n : ℕ} (A : BoundaryRenyiMagic.Op n) : ℝ :=
  RCLike.re A.trace

noncomputable def BoundaryRenyiMagic.splitBits (n m : ℕ)
    (x : BoundaryRenyiMagic.Bits (n + m)) : BoundaryRenyiMagic.Bits n × BoundaryRenyiMagic.Bits m :=
  (Fin.appendEquiv n m).symm x

/-- The tensor product in the computational basis of the combined register. -/
noncomputable def BoundaryRenyiMagic.tensor {n m : ℕ}
    (A : BoundaryRenyiMagic.Op n) (B : BoundaryRenyiMagic.Op m) :
    BoundaryRenyiMagic.Op (n + m) :=
  (Matrix.kronecker A B).submatrix (BoundaryRenyiMagic.splitBits n m)
    (BoundaryRenyiMagic.splitBits n m)

noncomputable def BoundaryRenyiMagic.gateH : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 / 2 : ℝ) : ℂ) •
    ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) + !![1, 0; 0, -1])

noncomputable def BoundaryRenyiMagic.gateS : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, Complex.I]

noncomputable def BoundaryRenyiMagic.gateCNOT {n : ℕ} (c t : Fin n) : BoundaryRenyiMagic.Op n :=
  Matrix.of fun x y => if x = Function.update y t (y t + y c) then 1 else 0

noncomputable def BoundaryRenyiMagic.localOp {n : ℕ} (j : Fin n)
    (A : Matrix (Fin 2) (Fin 2) ℂ) : BoundaryRenyiMagic.Op n :=
  Matrix.of fun x y =>
    ∏ i, Function.update (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) j A i (x i) (y i)

def BoundaryRenyiMagic.gates (n : ℕ) : Set (BoundaryRenyiMagic.Op n) :=
  {U | (∃ i : Fin n, U = BoundaryRenyiMagic.localOp i BoundaryRenyiMagic.gateH) ∨
    (∃ i : Fin n, U = BoundaryRenyiMagic.localOp i BoundaryRenyiMagic.gateS) ∨
    (∃ c t : Fin n, c ≠ t ∧ U = BoundaryRenyiMagic.gateCNOT c t)}

/-- Products of the generating Clifford gates and their adjoints. -/
noncomputable def BoundaryRenyiMagic.Clifford (n : ℕ) : Submonoid (BoundaryRenyiMagic.Op n) :=
  Submonoid.closure (BoundaryRenyiMagic.gates n ∪
    (fun U : BoundaryRenyiMagic.Op n => Uᴴ) '' BoundaryRenyiMagic.gates n)

noncomputable def BoundaryRenyiMagic.vacuum (n : ℕ) : BoundaryRenyiMagic.Op n :=
  Matrix.single (fun _ : Fin n => Fin.castSucc (Fin.last 0))
    (fun _ : Fin n => Fin.castSucc (Fin.last 0)) 1

def BoundaryRenyiMagic.PureStabilizer (n : ℕ) : Set (BoundaryRenyiMagic.Op n) :=
  {ρ | ∃ U : BoundaryRenyiMagic.Op n, U ∈ BoundaryRenyiMagic.Clifford n ∧
    ρ = U * BoundaryRenyiMagic.vacuum n * Uᴴ}

/-- The stabilizer states of §2, including convex mixtures. -/
def BoundaryRenyiMagic.stabilizerStates (n : ℕ) : Set (BoundaryRenyiMagic.Op n) :=
  convexHull ℝ (BoundaryRenyiMagic.PureStabilizer n)

/-- Support inclusion is reverse inclusion of the kernels. -/
def BoundaryRenyiMagic.SupportLE {n : ℕ} (ρ σ : BoundaryRenyiMagic.Op n) : Prop :=
  ∀ v : BoundaryRenyiMagic.Bits n → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0

noncomputable def BoundaryRenyiMagic.log2 (x : ℝ) : ℝ := Real.logb ((2 : ℕ) : ℝ) x

/-- The data-processing region from §2. -/
def BoundaryRenyiMagic.DPI (α z : ℝ) : Prop :=
  0 < z ∧ ((0 < α ∧ α < 1 ∧ max α (1 - α) ≤ z) ∨ α = 1 ∨
    (1 < α ∧ α ≤ ((2 : ℕ) : ℝ) ∧ α / ((2 : ℕ) : ℝ) ≤ z ∧ z ≤ α) ∨
    (((2 : ℕ) : ℝ) ≤ α ∧ α - 1 ≤ z ∧ z ≤ α))

noncomputable def BoundaryRenyiMagic.spectralPow {n : ℕ}
    (A : BoundaryRenyiMagic.Op n) (x : ℝ) : BoundaryRenyiMagic.Op n :=
  if h : A.IsHermitian then h.cfc (fun t => t ^ x) else 0

noncomputable def BoundaryRenyiMagic.spectralLog {n : ℕ}
    (A : BoundaryRenyiMagic.Op n) : BoundaryRenyiMagic.Op n :=
  if h : A.IsHermitian then h.cfc Real.log else 0

noncomputable def BoundaryRenyiMagic.Qaz {n : ℕ} (α z : ℝ)
    (ρ σ : BoundaryRenyiMagic.Op n) : ℝ :=
  BoundaryRenyiMagic.realTrace (BoundaryRenyiMagic.spectralPow
    (BoundaryRenyiMagic.spectralPow ρ (α / (((2 : ℕ) : ℝ) * z)) *
      BoundaryRenyiMagic.spectralPow σ ((1 - α) / z) *
      BoundaryRenyiMagic.spectralPow ρ (α / (((2 : ℕ) : ℝ) * z))) z)

/-- The divergence in Eq. (2), with its support convention and the Eq. (8) limit. -/
noncomputable def BoundaryRenyiMagic.Daz {n : ℕ} (α z : ℝ)
    (ρ σ : BoundaryRenyiMagic.Op n) : EReal := by
  classical
  exact if α = 1 then
      if BoundaryRenyiMagic.SupportLE ρ σ then
        ((BoundaryRenyiMagic.realTrace
          (ρ * (BoundaryRenyiMagic.spectralLog ρ - BoundaryRenyiMagic.spectralLog σ)) /
            Real.log ((2 : ℕ) : ℝ) : ℝ) : EReal)
      else ⊤
    else if (α < 1 ∧ ρ * σ ≠ 0) ∨ BoundaryRenyiMagic.SupportLE ρ σ then
      ((BoundaryRenyiMagic.log2 (BoundaryRenyiMagic.Qaz α z ρ σ) / (α - 1) : ℝ) : EReal)
    else ⊤

/-- The α-z Rényi relative entropy of magic in Eq. (10). -/
noncomputable def BoundaryRenyiMagic.magic {n : ℕ} (α z : ℝ)
    (ρ : BoundaryRenyiMagic.Op n) : EReal :=
  sInf ((fun σ : BoundaryRenyiMagic.Op n => BoundaryRenyiMagic.Daz α z ρ σ) ''
    BoundaryRenyiMagic.stabilizerStates n)

/-- The pairwise boundary additivity question in §5, p. 12. -/
def wishpool_target_prop : Prop :=
  ∀ α z : ℝ, BoundaryRenyiMagic.DPI α z → |(1 - α) / z| = 1 →
  ∀ n m : ℕ, (n = 2 ∨ n = 3) → (m = 2 ∨ m = 3) →
  ∀ (ρ : BoundaryRenyiMagic.Op n) (ω : BoundaryRenyiMagic.Op m),
    BoundaryRenyiMagic.IsState ρ → BoundaryRenyiMagic.IsState ω →
    BoundaryRenyiMagic.magic α z (BoundaryRenyiMagic.tensor ρ ω) =
      BoundaryRenyiMagic.magic α z ρ + BoundaryRenyiMagic.magic α z ω
