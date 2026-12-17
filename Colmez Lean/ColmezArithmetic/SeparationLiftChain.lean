import Lib.General.LinearAlgebra.TensorChains
import Lib.Weil.CompactLift.ThetaKernelDefs
import Lib.Adelic.AutomorphicForms.PAdicGauge

/-!
# From a jointly invariant chain to unweighted class tuples

This is the class expansion argument of Axiom Math, revision c578e9b1,
`New/UpperBound/Objects/LiftChains.lean`, specialized to an arbitrary
finite indexing type with a common initial form. We separate the
evaluation of a prefix, equivariance of a pure tensor, and descent of
the invariance test by one edge. The proof uses the generic kernel
and tensor libraries without the totally real parameter package.
-/

noncomputable section
open New New.Kernel NumberField Finset
open scoped Classical
namespace Colmez.LiftSum

variable {E : Type} [Field E] [CMType E] {n S : ℕ → Type}
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
    {κ : InfinitePlace E → ℕ → ℕ} {e : ℕ → InfinitePlace E → ℤ}
    {K : ∀ i, Subgroup (Gf E (n i))}
    (k : ∀ i, Kernel (n i) (n (i + 1)) κ (e i) (e (i + 1)) (K i) (S i))
    [∀ i, IsLevel (K i)]

def chain (f : ∀ i, S i) (r : ℕ) :=
  compUpTo (fun i => (k i).lift (f i)) r

def path (f : ∀ i, S i) (φ : AlgForm (n 0) κ (e 0)) (g : ∀ i, Gf E (n i)) (r : ℕ) :=
  compUpTo (fun i => (k i).jetMap ((k i).ω (g i, g (i+1)) (f i))) r (φ.val (g 0))

omit [∀ i, IsLevel (K i)] in
def points {r : ℕ} (c : ∀ i : Fin r, StdClasses (K i)) (g : ∀ i, Gf E (n i)) (i : ℕ) :
    Gf E (n i) := if h : i < r then (c ⟨i,h⟩).out else g i

variable {X V : Type} [Fintype X] [AddCommGroup V] [Module ℂ V] [Module ℚ V]
    {r : ℕ} {f : X → ∀ i, S i} {φ : AlgForm (n 0) κ (e 0)}
    {L : X → (WeylIndex (n r) κ → ℂ) →ₗ[ℂ] V}

omit [Module ℂ V] [Module ℚ V] in
private theorem points_step (r : ℕ) (g : ∀ i, Gf E (n i)) (F : (∀ i, Gf E (n i)) → V) :
    (∑ c : ∀ i : Fin (r+1), StdClasses (K i), F (points c g)) =
      ∑ q : StdClasses (K r), ∑ c : ∀ i : Fin r, StdClasses (K i),
        F (points c (Function.update g r q.out)) := by
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (Fin.snocEquiv (fun i : Fin (r+1) => StdClasses (K i))).symm
  intro c
  congr 1
  funext i
  rcases lt_trichotomy i r with h | rfl | h
  · simp [points, h, h.trans r.lt_succ_self, Fin.init]
  · simp [points, Fin.last]
  · simp [points, h.not_gt, h.not_ge, h.ne']

def moved (a : ∀ i, K i) (f : ∀ i, S i) (i : ℕ) :=
  (k i).ω ((a i).val, (a (i+1)).val) (f i)

/-- A single invariance test on tensors. This does not require that
each summand separately be fixed by the integrated levels. -/
def Joint (r : ℕ) (f : X → ∀ i, S i) (L : X → (WeylIndex (n r) κ → ℂ) →ₗ[ℂ] V) : Prop :=
  ∀ a : ∀ i, K i, (∀ i ≥ r, a i = 1) →
    ∀ β : TensorChain S r →ₗ[ℂ] (WeylIndex (n r) κ → ℂ),
    (∑ z, L z (β (TensorChain.pure (moved k a (f z)) r))) =
      ∑ z, L z (β (TensorChain.pure (f z) r))

private theorem translate (hφ : φ ∈ levelSpace (algFormRep κ (e 0)) (K 0))
    (a : ∀ i, K i) (f : ∀ i, S i) (r : ℕ) :
    chain k (moved k a f) r φ = algFormRep κ (e r) (a r).val (chain k f r φ) := by
  induction r with
  | zero =>
    simp only [chain, compUpTo_zero_apply]
    exact (show algFormRep κ (e 0) (a 0).val φ = φ by simpa using hφ (a 0)).symm
  | succ r ih =>
    change (k r).lift (moved k a f r) (chain k (moved k a f) r φ) =
      algFormRep κ (e (r+1)) (a (r+1)).val ((k r).lift (f r) (chain k f r φ))
    rw [ih, moved, Kernel.lift_equivariant]

private def evaluate (r : ℕ) (φ : AlgForm (n 0) κ (e 0)) (z : Gf E (n r)) :
    TensorChain S r →ₗ[ℂ] (WeylIndex (n r) κ → ℂ) :=
  LinearMap.proj z ∘ₗ Submodule.subtype _ ∘ₗ TensorChain.lift (fun i => (k i).lift) φ r

private theorem evaluate_pure (r : ℕ) (φ : AlgForm (n 0) κ (e 0)) (z : Gf E (n r))
    (d : ∀ i, S i) :
    evaluate k r φ z (TensorChain.pure d r) = (chain k d r φ).val z := by
  simp [evaluate, chain]

private def attach (r : ℕ) (z : Gf E (n r)) (y : Gf E (n (r+1)))
    (β : TensorChain S r →ₗ[ℂ] (WeylIndex (n r) κ → ℂ)) :
    TensorChain S (r+1) →ₗ[ℂ] (WeylIndex (n (r+1)) κ → ℂ) :=
  TensorProduct.lift ((k r).jetMap.compl₁₂ ((k r).ω (z,y)) β)

omit [∀ i, IsLevel (K i)] in
private theorem attach_pure (r : ℕ) (z : Gf E (n r)) (y : Gf E (n (r+1)))
    (β : TensorChain S r →ₗ[ℂ] (WeylIndex (n r) κ → ℂ)) (d : ∀ i, S i) :
    attach k r z y β (TensorChain.pure d (r+1)) =
      (k r).jetMap ((k r).ω (z,y) (d r)) (β (TensorChain.pure d r)) := rfl

variable {L' : X → (WeylIndex (n (r+1)) κ → ℂ) →ₗ[ℂ] V}

omit [Module ℚ V] [∀ i, IsLevel (K i)] in
private theorem descend (h : Joint k (r+1) f L') (z : Gf E (n r)) (y : Gf E (n (r+1))) :
    Joint k r f (fun t => L' t ∘ₗ (k r).jetMap ((k r).ω (z,y) (f t r))) := by
  intro a ha β
  have he := h a (fun i hi => ha i (by omega)) (attach k r z y β)
  simpa [attach_pure, moved, ha, Prod.mk_one_one] using he

omit [Module ℚ V] in
private theorem right_fixed (h : Joint k (r+1) f L')
    (hφ : φ ∈ levelSpace (algFormRep κ (e 0)) (K 0)) (y : Gf E (n (r+1))) :
    K r ≤ rightStabilizer (fun z => ∑ t,
      L' t ((k r).jetMap ((k r).ω (z,y) (f t r)) ((chain k (f t) r φ).val z))) := by
  intro b hb z
  let a : ∀ i, K i := Pi.mulSingle r ⟨b,hb⟩
  have ha (i : ℕ) (hi : i ≥ r+1) : a i = 1 := Pi.mulSingle_eq_of_ne (by omega) _
  have he := h a ha (attach k r z y (evaluate k r φ z))
  simp only [attach_pure, evaluate_pure, translate k hφ] at he
  have h₁ : (a r).val = b := by simp [a]
  have h₂ : a (r+1) = 1 := ha _ le_rfl
  simpa [moved, h₁, h₂, Kernel.omega_omega] using he

/-- Only the joint datum needs to descend. The stabilizers are
accounted for before the integrals are expanded into finite sums. -/
theorem expand (h : Joint k r f L)
    (hfree : ∀ i < r, ∀ z, classAut stdRatPoints (K i) z = ⊥)
    (hφ : φ ∈ levelSpace (algFormRep κ (e 0)) (K 0)) (g : ∀ i, Gf E (n i)) :
    (∑ t, L t ((chain k (f t) r φ).val (g r))) =
      ∑ c : ∀ i : Fin r, StdClasses (K i), ∑ t, L t (path k (f t) φ (points c g) r) := by
  induction r generalizing g with
  | zero => simp [path, points, chain, compUpTo]
  | succ r ih =>
    let F (t : X) (z : Gf E (n r)) :=
      (k r).jetMap ((k r).ω (z,g (r+1)) (f t r)) ((chain k (f t) r φ).val z)
    let G (z : Gf E (n r)) := ∑ t, L t (F t z)
    have hint : classIntegral stdRatPoints (K r) G =
        ∑ t, L t ((chain k (f t) (r+1) φ).val (g (r+1))) :=
      classIntegral_sum (f := F) univ (fun t => (L t).toAddMonoidHom) (fun _ => 1)
        (fun _ => (k r).integrand_mem_smoothInvariants ..) (by simp [G])
    have hinv : K r ≤ rightStabilizer G := right_fixed k h hφ _
    have hsum : classIntegral stdRatPoints (K r) G = ∑ z : StdClasses (K r), G z.out := by
      rw [classIntegral_eq_classSum hinv, classSum, finsum_eq_sum_of_fintype]
      exact sum_congr rfl fun z _ => by simp [hfree r]
    rw [← hint, hsum, points_step r g (fun q => ∑ t, L t (path k (f t) φ q (r+1)))]
    refine sum_congr rfl fun z _ => ?_
    have he := ih (descend k h z.out (g (r+1))) (fun i hi => hfree i (by omega))
      (Function.update g r z.out)
    have htail (c : ∀ i : Fin r, StdClasses (K i)) :
        points c (Function.update g r z.out) r = z.out ∧
          points c (Function.update g r z.out) (r+1) = g (r+1) := by simp [points]
    simpa only [G, F, path, LinearMap.comp_apply, compUpTo_succ_apply, Function.update_self,
      fun c => (htail c).1, fun c => (htail c).2] using he

end Colmez.LiftSum
