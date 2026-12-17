import ColmezArithmetic.LocalInterpolation
import Lib.GLn.SchurModule.SchurMatrix
import Lib.Weil.Construction.ThetaJets

/-!
# From Schur entries to simultaneous tests by minor products

At a fixed place and height every column starts from the same list
of input directions. Lists may subsequently be changed independently
at each height. The factor `detPow` is retained when passing between
the input and output ranks. The identities specialize the Schur
expansion from Axiom Math's `Lib.GLn.SchurModule.SchurMatrix`.
-/

noncomputable section
namespace Colmez.Local

open New New.GL Finset Fintype MvPolynomial Matrix

variable {I n m R : Type} [Fintype I] [DecidableEq I] [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [CommRing R] {κ : I → ℕ → ℕ}

/-- A direction list for every place and height. Here n indexes the
input coordinates and m the output coordinates. -/
abbrev Lists (I n m R : Type) [Fintype m] :=
  I → (h : Fin (card m)) → Matrix n (Fin h) R

def initial (m : Type) [Fintype m] (y : I → n → ℕ → R) : Lists I n m R :=
  fun i _ => Matrix.of fun a j => y i a j.val

/-- The determinant for one column, written as a matrix product in
the polynomial ring of differential operators. -/
def minorMatrix {h : ℕ} (i : I) (rows : Fin h → m) (u : Matrix n (Fin h) R) :
    Matrix (Fin h) (Fin h) (MvPolynomial (I × m × n) R) :=
  (Matrix.of fun b a => X (i, rows b, a)) * u.map C

def test (t : WeylIndex m κ) (u : Lists I n m R) : MvPolynomial (I × m × n) R :=
  ∏ i : I, ∏ h : Fin (card m), ∏ j : Fin (κ i h),
    (minorMatrix i ((t i).1 h j) (u i h)).det

def inputPoly (m R : Type) [Fintype m] [CommRing R] (s : WeylIndex n κ) :
    MatrixPoly (Σ _ : I, n) R :=
  nablaBasis R (fun _ : I => n) κ s *
    detPow R (fun _ : I => n) (schurDetExp (fun _ : I => n) (fun _ : I => m) κ)

/-- The polynomial identity before applying the jet functional. -/
theorem test_eq_expansion (hκ : FitsRanks (fun _ : I => n) (fun _ : I => m) κ)
    (t : WeylIndex m κ) (y : (Σ _ : I, n) × ℕ → R) :
    test t (initial m (fun i a k => y (⟨i, a⟩, k))) =
      ∑ s : WeylIndex n κ, eval y (inputPoly m R s) •
        schur κ (fun i : I => Matrix.of fun (b : m) (a : n) => X (i, b, a)) t s := by
  let z (i : I) : Matrix m n (MvPolynomial (I × m × n) R) := Matrix.of fun b a => X (i, b, a)
  have he : test t (initial m (fun i a k => y (⟨i, a⟩, k))) =
      eval (C ∘ y) (rowSubst z (nablaBasis _ (fun _ : I => m) κ t)) := by
    simp only [test, nablaBasis, tableauPoly, minor, map_prod, AlgHom.map_det, RingHom.map_det]
    refine prod_congr rfl fun i _ => prod_congr rfl fun h _ => prod_congr rfl fun j _ => ?_
    apply congrArg Matrix.det
    ext b k : 1
    simp [minorMatrix, initial, z, rowSubst]
    rfl
  rw [he, ← sum_schur_smul_nablaBasis hκ z t, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [smul_eval, ← map_nablaBasis C, ← map_detPow C, ← map_mul, ← map_eval, smul_eq_C_mul,
    mul_comm]
  rfl

variable {p : ℕ} [Fact p.Prime]

theorem inputPoly_independent (n m : Type) [Fintype n] [DecidableEq n] [Fintype m]
    (κ : I → ℕ → ℕ) :
    LinearIndependent (IsLocalRing.ResidueField (valRingCp p)) (fun s : WeylIndex n κ =>
      (inputPoly m (valRingCp p) s).map (IsLocalRing.residue (valRingCp p))) := by
  simpa only [inputPoly, map_mul, map_nablaBasis, map_detPow] using
    linearIndependent_nablaBasis_mul_detPow (schurDetExp (fun _ : I => n) (fun _ : I => m) κ)

/-- With one integral Y, for every series in a finite family and
every output filling, the product of minors controls the entire row.
The finite family can include all translated sections of one edge. -/
theorem simultaneous_schur {J : Type} [Fintype J]
    (hκ : FitsRanks (fun _ : I => n) (fun _ : I => m) κ)
    (F : J → MvPowerSeries (I × m × n) ℂ_[p]) :
    ∃ y : I → n → ℕ → valRingCp p,
      ∀ (j : J) (t : WeylIndex m κ) (s : WeylIndex n κ),
        ‖schurJet κ (F j) t s‖ ≤
          ‖jet ℂ_[p] (test t (initial m fun i a k => (y i a k : ℂ_[p]))) (F j)‖ := by
  obtain ⟨y, hy⟩ := interpolate _ (inputPoly_independent (p := p) n m κ)
    (fun j : J × WeylIndex m κ => schurJet κ (F j.1) j.2)
  refine ⟨fun i a k => y (⟨i, a⟩, k), fun j t s => (hy (j, t) s).trans_eq ?_⟩
  rw [test_eq_expansion hκ t (fun x => (y x : ℂ_[p])), map_sum, LinearMap.sum_apply]
  refine congrArg norm (Finset.sum_congr rfl fun u _ => ?_)
  have he : ((eval y (inputPoly m (valRingCp p) u) : valRingCp p) : ℂ_[p]) =
      eval (fun x => (y x : ℂ_[p])) (inputPoly m ℂ_[p] u) := by
    rw [← show (inputPoly m (valRingCp p) u).map (valRingCp p).subtype =
      inputPoly m ℂ_[p] u by simp only [inputPoly, map_mul, map_nablaBasis, map_detPow]]
    exact map_eval (valRingCp p).subtype y _
  rw [LinearMap.map_smul₂, smul_eq_mul, mul_comm, he]
  rfl

end Colmez.Local
