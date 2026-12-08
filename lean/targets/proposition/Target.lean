import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.Polynomial.Pochhammer

open scoped BigOperators

/-- The elementary symmetric polynomial of the indexed entries of a vector. -/
noncomputable def KalmykovKarpLogConcavity.esymm {p : ℕ} (a : Fin p → ℝ) (k : ℕ) : ℝ :=
  ((Finset.univ : Finset (Fin p)).val.map a).esymm k

/-- The consecutive comparisons of equation (13), with the degree-zero term equal to one. -/
def KalmykovKarpLogConcavity.cond13 {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ) : Prop :=
  ∀ j : ℕ, j < p →
    esymm b (q - j) / esymm a (p - j) ≤
      esymm b (q - j - 1) / esymm a (p - j - 1)

/-- The rising factorial product ratio of the unshifted blocks. -/
noncomputable def KalmykovKarpLogConcavity.pochRatio {p q : ℕ}
    (a : Fin p → ℝ) (b : Fin q → ℝ) (n : ℕ) : ℝ :=
  (∏ i, (ascPochhammer ℝ n).eval (a i)) /
    ∏ j, (ascPochhammer ℝ n).eval (b j)

/-- The Gamma product ratio of the shifted blocks. -/
noncomputable def KalmykovKarpLogConcavity.gammaRatio {p q : ℕ}
    (a : Fin p → ℝ) (b : Fin q → ℝ) (t : ℝ) : ℝ :=
  (∏ i, Real.Gamma (a i + t)) / ∏ j, Real.Gamma (b j + t)

/-- The series of equation (3) after cancellation of the shifted Gamma factors. -/
noncomputable def KalmykovKarpLogConcavity.fval {p₁ q₁ p₂ q₂ : ℕ}
    (a₁ : Fin p₁ → ℝ) (b₁ : Fin q₁ → ℝ)
    (a₂ : Fin p₂ → ℝ) (b₂ : Fin q₂ → ℝ) (μ x : ℝ) : ℝ :=
  ∑' n : ℕ, pochRatio a₁ b₁ n * gammaRatio a₂ b₂ (μ + n) * x ^ n / (n.factorial : ℝ)

open KalmykovKarpLogConcavity

/-- The function log-concavity clause of Conjecture 2 for nonnegative real arguments. -/
def wishpool_target_prop : Prop :=
  ∀ (p₁ q₁ p₂ q₂ : ℕ)
    (a₁ : Fin p₁ → ℝ) (b₁ : Fin q₁ → ℝ)
    (a₂ : Fin p₂ → ℝ) (b₂ : Fin q₂ → ℝ),
    p₁ ≤ q₁ → 1 ≤ p₂ → p₂ ≤ q₂ →
      (∀ i, 0 < a₁ i) → (∀ j, 0 < b₁ j) →
      (∀ i, 0 < a₂ i) → (∀ j, 0 < b₂ j) →
      cond13 a₁ b₁ → cond13 a₂ b₂ →
      ∀ x : ℝ, 0 ≤ x →
        (∀ μ : ℝ, 1 ≤ μ → 0 < fval a₁ b₁ a₂ b₂ μ x) ∧
          ConcaveOn ℝ (Set.Ici 1) (fun μ => Real.log (fval a₁ b₁ a₂ b₂ μ x))
