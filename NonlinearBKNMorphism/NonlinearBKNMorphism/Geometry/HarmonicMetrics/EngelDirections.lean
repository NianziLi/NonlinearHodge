import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Lie.Engel
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import NonlinearBKNMorphism.Geometry.HiggsBundles.VeroneseReductivity

noncomputable section
open NormedSpace
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles.AffineCoordinates
open ComplexFiberBundle.Geometry.HiggsBundles.Veronese
open private connected_unip_group unip_zar from
  NonlinearBKNMorphism.Geometry.HiggsBundles.VeroneseReductivity

namespace ComplexFiberBundle.Geometry.HarmonicMetrics.AlgebraicTangents

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-- Reductivity also detects normal unipotent subgroups before taking
their Zariski closure. -/
theorem normal_unipotent_trivial (R : ReductiveGroup) (D : Subgroup (LinearUnits R.n))
    (hD : D ≤ R.subgroup)
    (hu : ∀ x ∈ D, IsUnipotent x)
    (hn : ∀ g ∈ R.subgroup, ∀ x ∈ D, g * x * g⁻¹ ∈ D) :
    ∀ x ∈ D, x = 1 := by
  let C := linearUnitCoordinates R.n
  let U := C.closureSubgroup D
  have sub : (U : Set (LinearUnits R.n)) ⊆ R.subgroup := by
    intro x hx
    rw [← R.closed]
    exact fun F hF => hx F fun y hy => hF y (hD hy)
  have hDU : (D : Set (LinearUnits R.n)) ⊆ U := subset_zar entries _
  have closed : zarClosure (U : Set (LinearUnits R.n)) = (U : Set (LinearUnits R.n)) := by
    refine Set.Subset.antisymm ?_ (subset_zar entries _)
    intro x hx F hF
    exact hx F fun y hy => hy F hF
  have unip : ∀ x ∈ U, IsUnipotent x :=
    fun _ hx => unip_zar (D := (D : Set (LinearUnits R.n))) hu hx
  have normal : ∀ g ∈ R.subgroup, ∀ x ∈ U, g * x * g⁻¹ ∈ U := by
    intro g hg x hx
    have hpoly : PolyMap entries entries (fun x => g * x * g⁻¹) :=
      fun i => (C.right g⁻¹ i).comp (C.left g)
    exact hpoly.maps_zar (D := (D : Set (LinearUnits R.n))) (E := (D : Set (LinearUnits R.n)))
      (fun y hy => hDU (hn g hg y hy)) hx
  intro x hx
  exact R.reductive U sub closed (connected_unip_group U closed unip) normal unip x (hDU hx)

section Engel
open LieModule
local instance (n : ℕ) : LieRing (Module.End ℂ (Fin n → ℂ)) := LieRing.ofAssociativeRing
variable (R : ReductiveGroup) (J : LieSubalgebra ℂ (Module.End ℂ (Fin R.n → ℂ)))

private abbrev terms (k : ℕ) := lowerCentralSeries ℂ J (Fin R.n → ℂ) k

private theorem lower_action {x : Module.End ℂ (Fin R.n → ℂ)} (hx : x ∈ J)
    {k : ℕ} {v : Fin R.n → ℂ} (hv : v ∈ terms R J k) :
    x v ∈ terms R J (k+1) := by
  rw [terms,lowerCentralSeries_succ]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top (⟨x,hx⟩ : J)) hv

variable (hs : ∀ g : R.Points, ∀ x ∈ J, g.val.val * x * (g⁻¹).val.val ∈ J)

include hs in
private theorem terms_stable (g : R.Points) (k : ℕ) :
    ((terms R J k : Submodule ℂ (Fin R.n → ℂ)).map g.val.val) ≤
      (terms R J k : Submodule ℂ (Fin R.n → ℂ)) := by
  unfold terms
  induction k with
  | zero => simp
  | succ k ih =>
    rw [lowerCentralSeries_succ,LieSubmodule.lieIdeal_oper_eq_linear_span',
      Submodule.map_span, Submodule.span_le]
    rintro _ ⟨m,⟨x,_,v,hv,rfl⟩,rfl⟩
    have hv' : g.val.val v ∈ terms R J k := ih (Submodule.mem_map_of_mem hv)
    have hm := lower_action R J (hs g x.val x.property) hv'
    have he : (g.val.val * x.val * (g⁻¹).val.val) (g.val.val v) = g.val.val (x.val v) := by
      change (g.val.val * x.val * (g.val⁻¹).val * g.val.val) v = _
      rw [mul_assoc,Units.inv_mul,mul_one]
      rfl
    unfold terms at hm
    rw [he, lowerCentralSeries_succ] at hm
    rw [← LieSubmodule.lieIdeal_oper_eq_linear_span']
    exact hm

/-- The changes acting as the identity on all successive quotients
of the lower central series. -/
private def lowers (a : LinearUnits R.n) : Prop :=
  ∀ k : ℕ, ∀ v ∈ terms R J k, a.val v - v ∈ terms R J (k+1)

include hs in
private theorem stable_apply (g : LinearUnits R.n) (hg : g ∈ R.subgroup)
    {k : ℕ} {v : Fin R.n → ℂ} (hv : v ∈ terms R J k) : g.val v ∈ terms R J k :=
  terms_stable R J hs ⟨g,hg⟩ k (Submodule.mem_map_of_mem hv)

private def loweringSubgroup (hs : ∀ g : R.Points, ∀ x ∈ J,
    g.val.val * x * (g⁻¹).val.val ∈ J) : Subgroup (LinearUnits R.n) where
  carrier := {a | a ∈ R.subgroup ∧ lowers R J a}
  one_mem' := ⟨R.subgroup.one_mem,fun k v _ => by
    change v - v ∈ _
    rw [sub_self]
    exact (terms R J (k+1)).zero_mem⟩
  mul_mem' := by
    rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    refine ⟨R.subgroup.mul_mem ha hb,fun k v hv => ?_⟩
    have h := (terms R J (k+1)).add_mem
      (ha' k _ (stable_apply R J hs b hb hv)) (hb' k v hv)
    rw [sub_add_sub_cancel] at h
    exact h
  inv_mem' := by
    rintro a ⟨ha,ha'⟩
    refine ⟨R.subgroup.inv_mem ha,fun k v hv => ?_⟩
    have h := (terms R J (k+1)).neg_mem
      (ha' k _ (stable_apply R J hs a⁻¹ (R.subgroup.inv_mem ha) hv))
    have e : a.val ((a⁻¹).val v) = v := by
      change (a.val * (a⁻¹).val) v = v
      rw [Units.mul_inv]
      rfl
    rw [e,neg_sub] at h
    exact h

include hs in
private theorem lowering_normal (g : LinearUnits R.n) (hg : g ∈ R.subgroup)
    (a : LinearUnits R.n) (ha : a ∈ loweringSubgroup R J hs) :
    g * a * g⁻¹ ∈ loweringSubgroup R J hs := by
  refine ⟨R.subgroup.mul_mem (R.subgroup.mul_mem hg ha.1) (R.subgroup.inv_mem hg),
    fun k v hv => ?_⟩
  have h := stable_apply R J hs g hg
    (ha.2 k _ (stable_apply R J hs g⁻¹ (R.subgroup.inv_mem hg) hv))
  have e : g.val ((g⁻¹).val v) = v := by
    change (g.val * (g⁻¹).val) v = v
    rw [Units.mul_inv]
    rfl
  rw [map_sub,e] at h
  exact h

private theorem lowering_unipotent (hn : ∀ x ∈ J, _root_.IsNilpotent x)
    (a : LinearUnits R.n) (ha : lowers R J a) : IsUnipotent a := by
  have H : LieModule.IsNilpotent J (Fin R.n → ℂ) :=
    (LieModule.isNilpotent_iff_forall' (R := ℂ)).mpr fun x => hn x.val x.property
  obtain ⟨k,hk⟩ := (LieModule.isNilpotent_iff ℂ J (Fin R.n → ℂ)).mp H
  refine ⟨k,LinearMap.ext fun v => ?_⟩
  have aux (n : ℕ) : ((a.val - 1) ^ n) v ∈ terms R J n := by
    induction n with
    | zero => exact LieSubmodule.mem_top _
    | succ n ih =>
      rw [pow_succ']
      exact ha n _ ih
  have he := aux k
  unfold terms at he
  rw [hk] at he
  exact he

private theorem exp_lowers {x : Module.End ℂ (Fin R.n → ℂ)} (hx : x ∈ J) (t : ℂ)
    (a : LinearUnits R.n) (ha : a.val =
      (exp (t • LinearMap.toContinuousLinearMap x)).toLinearMap) : lowers R J a := by
  intro k v hv
  let X := t • LinearMap.toContinuousLinearMap x
  let N := (terms R J (k+1) : Submodule ℂ (Fin R.n → ℂ))
  let : IsClosed (N : Set (Fin R.n → ℂ)) := N.isClosed_of_finiteDimensional
  let q := LinearMap.toContinuousLinearMap N.mkQ
  let P := q.comp (ContinuousLinearMap.apply ℂ (Fin R.n → ℂ) v)
  have hpower (n : ℕ) : (X ^ (n+1)) v ∈ N := by
    induction n with
    | zero =>
      rw [pow_one]
      exact lower_action R J (J.smul_mem t hx) hv
    | succ n ih =>
      rw [pow_succ']
      exact lower_action R J (J.smul_mem t hx)
        (antitone_lowerCentralSeries ℂ J (Fin R.n → ℂ) (Nat.le_succ k) ih)
  have hs := P.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X)
  have hq : P (exp X) = q v := by
    rw [← hs.tsum_eq,tsum_eq_single 0]
    · simp only [Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,one_smul]
      rfl
    · intro b hb
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
      rw [map_smul]
      have h : P (X ^ (n+1)) = 0 := (Submodule.Quotient.mk_eq_zero N).mpr (hpower n)
      rw [h,smul_zero]
  rw [ha]
  apply (Submodule.Quotient.mk_eq_zero N).mp
  change q (exp X v - v) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr hq

/-- In a reductive matrix group, an invariant Lie algebra of nilpotent
directions whose exponential lines lie in the group is zero. -/
theorem nil_dirs_zero (hn : ∀ x ∈ J, _root_.IsNilpotent x)
    (hs : ∀ g : R.Points, ∀ x ∈ J, g.val.val * x * (g⁻¹).val.val ∈ J)
    (he : ∀ x ∈ J, ∀ t : ℂ, ∃ g : R.Points,
      g.val.val = (exp (t • LinearMap.toContinuousLinearMap x)).toLinearMap) :
    ∀ x ∈ J, x = 0 := by
  have h := normal_unipotent_trivial R (loweringSubgroup R J hs) (fun _ ha => ha.1)
    (fun a ha => lowering_unipotent R J hn a ha.2) (lowering_normal R J hs)
  intro x hx
  let X := LinearMap.toContinuousLinearMap x
  have hline : (fun t : ℂ => exp (t • X)) = fun _ => 1 := by
    funext t
    obtain ⟨g,hg⟩ := he x hx t
    have eg : g.val = 1 := h g.val ⟨g.property,exp_lowers R J hx t g.val hg⟩
    exact ContinuousLinearMap.ext fun v =>
      LinearMap.congr_fun (hg.symm.trans (congrArg Units.val eg)) v
  have hd := hasDerivAt_exp_smul_const X (0 : ℂ)
  rw [hline] at hd
  have hz : exp ((0 : ℂ) • X) * X = X := by
    rw [zero_smul ℂ X,exp_zero,one_mul]
  have hx0 : X = 0 := hz.symm.trans (hd.unique (hasDerivAt_const _ _))
  exact congrArg ContinuousLinearMap.toLinearMap hx0

end Engel

end ComplexFiberBundle.Geometry.HarmonicMetrics.AlgebraicTangents
end
