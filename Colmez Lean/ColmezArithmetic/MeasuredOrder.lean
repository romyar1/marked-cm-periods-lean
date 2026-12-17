import ColmezArithmetic.MeasuredAxis
import ColmezArithmetic.Symbol

/-!
# Cotangent coordinates in the scalar dual of the full CM order

The split order is the image of the CM integers after extension of
scalars. At a local generator m the map r ↦ r·m covers the Lie lattice
up to a local unit. Its transpose sends the coordinate differential
to r ↦ mᵢ r(τᵢ). The vector e(τᵢ)/mᵢ pairs with this differential as 1
and with the other coordinate differentials as 0.
-/

noncomputable section
open NumberField New.Colmez Finset
open scoped Classical
namespace Colmez.Measured
variable {E K L ι : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L] [DecidableEq ι]
    {M : Submodule (𝓞 L) (ι → L)}

def order (E : Type) [Field E] [NumberField E] (φ : K →ₐ[ℚ] L) :=
  typeLattice (fun ρ : E →ₐ[ℚ] K => integralLabel (φ.comp ρ))

variable (τ : ι → (E →ₐ[ℚ] K)) (φ : K →ₐ[ℚ] L)

omit [DecidableEq ι] in
theorem restrict_order {r : (E →ₐ[ℚ] K) → 𝓞 L} (hr : r ∈ order E φ) :
    (r ∘ τ) ∈ typeLattice (fun j => integralLabel (φ.comp (τ j))) := by
  induction hr using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    exact conjVec_mem_typeLattice _ a
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a _ _ hx => exact Submodule.smul_mem _ a hx

omit [DecidableEq ι] in
theorem extend_order {u : ι → 𝓞 L}
    (hu : u ∈ typeLattice (fun j => integralLabel (φ.comp (τ j)))) :
    ∃ r ∈ order E φ, r ∘ τ = u := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    exact ⟨_,conjVec_mem_typeLattice (fun ρ : (E →ₐ[ℚ] K) => integralLabel (φ.comp ρ)) a,rfl⟩
  | zero => exact ⟨0,Submodule.zero_mem _,rfl⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨x,hx,rfl⟩ := hx
    obtain ⟨y,hy,rfl⟩ := hy
    exact ⟨x+y,Submodule.add_mem _ hx hy,rfl⟩
  | smul a _ _ hx =>
    obtain ⟨x,hx,rfl⟩ := hx
    exact ⟨a • x,Submodule.smul_mem _ _ hx,rfl⟩

variable {P : Ideal (𝓞 L)} (F : LocalFrame (fun j => φ.comp (τ j)) M P)

def orbitMap (hM : CyclicFrame (fun j => φ.comp (τ j)) M) : order E φ →ₗ[𝓞 L] M where
  toFun r := ⟨mulK (r.val ∘ τ) F.m,mulK_mem _ M hM.stable (restrict_order τ φ r.property) F.mem⟩
  map_add' r u := by
    apply Subtype.ext
    funext i
    change algebraMap (𝓞 L) L (r.val (τ i) + u.val (τ i)) * _ = _
    rw [map_add,add_mul]
    rfl
  map_smul' a r := by
    apply Subtype.ext
    funext i
    change algebraMap (𝓞 L) L (a * r.val (τ i)) * _ = a • (algebraMap (𝓞 L) L (r.val (τ i)) * _)
    rw [map_mul,Algebra.smul_def,mul_assoc]

theorem orbit_covers (hM : CyclicFrame (fun j => φ.comp (τ j)) M) (v : M) :
    ∃ r, orbitMap τ φ F hM r = F.s • v := by
  obtain ⟨u,hu,he⟩ := F.cover v.val v.property
  obtain ⟨r,hr,rfl⟩ := extend_order τ φ hu
  exact ⟨⟨r,hr⟩,Subtype.ext he.symm⟩

def lifted (m : ι → L) (i : ι) : ((E →ₐ[ℚ] K) → L) →ₗ[L] L :=
  (LinearMap.proj (R := L) (φ := fun _ => L) (τ i)).smulRight (m i)

theorem lifted_orbit (hM : CyclicFrame (fun j => φ.comp (τ j)) M)
    (i : ι) (r : order E φ) :
    lifted τ F.m i (fun ρ => (r.val ρ : L)) = (orbitMap τ φ F hM r).val i := rfl

def opposite (m : ι → L) (i : ι) : (E →ₐ[ℚ] K) → L := Pi.single (τ i) (m i)⁻¹

theorem lifted_opposite (hτ : Function.Injective τ)
    (hM : CyclicFrame (fun j => φ.comp (τ j)) M) (i j : ι) :
    lifted τ F.m j (opposite τ F.m i) = if j = i then 1 else 0 := by
  change (Pi.single (τ i) (F.m i)⁻¹ : (E →ₐ[ℚ] K) → L) (τ j) * F.m j = _
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same,inv_mul_cancel₀ (F.nonzero hM i),ite_eq_left rfl]
  rw [Pi.single_eq_of_ne (hτ.ne h),zero_mul,ite_eq_right h]

variable [IsGalois ℚ K]

omit [DecidableEq ι] in
theorem order_axis (ρ : (E →ₐ[ℚ] K)) (a : 𝓞 L) :
    Pi.single ρ a ∈ order E φ ↔ a ∈ (fullIdeal ρ).map (integralLabel φ) := by
  have hi : Function.Injective (fun ψ : (E →ₐ[ℚ] K) => φ.comp ψ) :=
    label_comp_injective Function.injective_id φ
  rw [order,single_mem_typeLattice_iff _ (family_injective hi)
    (local_integral_labels _) ρ a,fullIdeal,label_product _ _ (notMem_erase _ _)]
  exact Iff.of_eq (congrArg (fun I : Ideal (𝓞 L) => a ∈ I)
    (family_extension (fun ψ : (E →ₐ[ℚ] K) => ψ) φ ρ))

variable [Fintype ι]

theorem full_factor (hτ : Function.Injective τ) (hM : CyclicFrame (fun j => φ.comp (τ j)) M)
    (hfg : M.FG) (i : ι) :
    (fullIdeal (τ i)).map (integralLabel φ) = differentialDenom M i *
      (projectedIdeal (Set.range τ) (τ i)).map (integralLabel φ) := by
  rw [fullIdeal, family_axis hτ, Ideal.map_mul, differential_eq (label_comp_injective hτ φ) hM hfg,
    family_extension]
  rfl

end Colmez.Measured
