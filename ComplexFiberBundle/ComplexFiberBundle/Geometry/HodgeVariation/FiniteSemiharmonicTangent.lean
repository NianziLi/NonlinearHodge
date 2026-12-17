import ComplexFiberBundle.Geometry.HodgeVariation.FiniteJointClasses
import ComplexFiberBundle.Geometry.HodgeVariation.FiniteBeltramiBase
import ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicBaseChange
noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι L : Type*} [TopologicalSpace X]
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas X ι} {J : AdjointFrames j L} {P : HiggsData J}


variable {D : PrincipalJet J}
open OrbitDefect.CompactJet

/-- Any linear family of normalized representatives with distinct
joint classes is finite dimensional. -/
theorem finite_normalized [CompactSpace X] (M : HitchinConnection P D)
    {A : Type*} [AddCommGroup A] [Module ℂ A]
    (β : A →ₗ[ℂ] semiharmonicTriples P)
    (hβ : Function.Injective ((jointClass P).comp β))
    (h₀ : ∀ y, (β y).val.1 = 0) : FiniteDimensional ℂ A := by
  obtain ⟨k,i,W,μ,hW,_,_,hD,hw,hc⟩ := compact_domains j
  let _ : ∀ a, CompactSpace (W a) := hW
  let V := {s | ∃ y, ‖readRows P i hw (β y)‖ ≤ 1 ∧ β y = s}
  have hl (q : ι) (D : Set ℂ) (hD : IsCompact D) (hk : D ⊆ (j.e q).target) :
      ∃ B : ℝ, ∀ s ∈ V, ∀ z ∈ D, unit_coeffs s q z B ∧ first_bound s q z B := by
    obtain ⟨B,hB⟩ := compact_bound P i W hc q D hD hk
    obtain ⟨C,hC⟩ := compact_zeroth M (fun _ _ => 0)
      (fun _ => continuousOn_const) q D hD hk B
    refine ⟨max B C,?_⟩
    rintro _ ⟨y,hy,rfl⟩ z hz
    have hbase : base_condition (β y) (fun _ _ => 0) := by
      intro j z _
      simp only [h₀,Pi.zero_apply,star_zero,zero_mul]
      exact ScalarBar.fixed z 0
    have hv := hB _ (readRows_bound i hw (β y) hy) z hz
    obtain ⟨h₁,h₂⟩ := hC (β y) hbase z hz hv
    refine ⟨hv.mono (le_max_left _ _),⟨_,hbase q z (hk hz),?_⟩,fun l => ?_⟩
    · rw [norm_star]
      exact h₁.trans (le_max_right _ _)
    · obtain ⟨⟨d,hd,hd'⟩,e,he,he'⟩ := h₂ l
      exact ⟨⟨d,hd,hd'.trans (le_max_right _ _)⟩,e,he,he'.trans (le_max_right _ _)⟩
  let F := (readRows P i hw).comp β
  have hi : Function.Injective F := by
    intro u v he
    have hz : F (u - v) = 0 := by rw [map_sub,he,sub_self]
    apply hβ
    rw [← sub_eq_zero,← map_sub]
    apply value_zero
    intro x
    obtain ⟨a,ha,hz'⟩ := hc x
    refine ⟨i a,ha,fun r => ?_⟩
    exact congrArg (fun t : ∀ b : Fin k, Row L → ContinuousMap (W b) ℂ =>
      t a r ⟨j.e (i a) x,interior_subset hz'⟩) hz
  let S := fun (a : Fin k) (r : Row L) =>
    {u : ContinuousMap (W a) ℂ | ∃ s ∈ V, ∀ t : W a, value s (i a) r t.val = u t}
  have hp (a : Fin k) (r : Row L) : IsCompact (closure (S a r)) :=
    compact_coefficients V (i a) _ (hw a) (hD a).1 (hl (i a)) r (S a r) (fun _ h => h)
  apply finite_of_precompact F hi
  have h := isCompact_univ_pi (fun a => isCompact_univ_pi (hp a))
  apply h.of_isClosed_subset isClosed_closure
  apply closure_minimal _ h.isClosed
  rintro z ⟨⟨y,rfl⟩,hy⟩ a _ r _
  exact subset_closure ⟨β y,⟨y,mem_closedBall_zero_iff.mp hy,rfl⟩,fun _ => rfl⟩

open LinearizedHodge

theorem linear_section {A B E : Type*}
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup E] [Module ℂ E]
    (U : Submodule ℂ A) (q : A →ₗ[ℂ] B) (f : E →ₗ[ℂ] B)
    (hs : ∀ x, ∃ a ∈ U, q a = f x) :
    ∃ b : E →ₗ[ℂ] A, ∀ x, b x ∈ U ∧ q (b x) = f x := by
  let g := q.comp U.subtype
  have h (x : E) : f x ∈ g.range := by
    obtain ⟨a,ha,he⟩ := hs x
    exact ⟨⟨a,ha⟩,he⟩
  let v := f.codRestrict g.range h
  obtain ⟨r,hr⟩ := Module.projective_lifting_property g.rangeRestrict v
    (LinearMap.range_eq_top.mp g.range_rangeRestrict)
  exact ⟨U.subtype.comp r,fun x => ⟨(r x).property,
    congrArg Subtype.val (show g.rangeRestrict (r x) = v x from DFunLike.congr_fun hr x)⟩⟩

theorem finite_of_kernel {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (f : E →ₗ[ℂ] F)
    [FiniteDimensional ℂ F] [FiniteDimensional ℂ f.ker] : FiniteDimensional ℂ E := by
  obtain ⟨r,hr⟩ := f.ker.subtype.exists_leftInverse_of_injective f.ker.ker_subtype
  apply FiniteDimensional.of_injective (r.prod f)
  intro x y he
  have h₀ : f (x - y) = 0 := by rw [map_sub,sub_eq_zero]; exact congrArg Prod.snd he
  let z : f.ker := ⟨x - y,h₀⟩
  have hz : r (x-y) = z := DFunLike.congr_fun hr z
  have hr' : r x = r y := congrArg Prod.fst he
  rw [map_sub,hr',sub_self] at hz
  exact sub_eq_zero.mp (congrArg Subtype.val hz.symm)

theorem vertical_section (M : HitchinConnection P D) :
    ∃ β : (tangentProjection M).ker →ₗ[ℂ] semiharmonicTriples P,
      (∀ x, (β x).val.1 = 0) ∧ Function.Injective ((jointClass P).comp β) := by
  let f := tangentProjection M
  let U : Submodule ℂ (semiharmonicTriples P) := {
    carrier := {s | s.val.1 = 0}
    zero_mem' := rfl
    add_mem' := by
      intro a b ha hb
      change a.val.1 = 0 at ha
      change b.val.1 = 0 at hb
      change a.val.1 + b.val.1 = 0
      rw [ha,hb,add_zero]
    smul_mem' := by
      intro c a ha
      change a.val.1 = 0 at ha
      change c • a.val.1 = 0
      rw [ha,smul_zero] }
  have hs (x : f.ker) : ∃ a ∈ U, tangentClass M a = f.ker.subtype x := by
    have hf : forgetCurve M x.val = classOf (zeroBase j) := by
      apply (baseEquiv j).injective
      rw [← tangentProjection_comparison]
      exact (show f x.val = 0 from x.property).trans
        ((map_zero (baseChanges j).mkQ).symm)
    obtain ⟨b,p,h,he⟩ := prescribedBeltrami M x.val (zeroBase j) hf
    exact ⟨representative h,rfl,he⟩
  obtain ⟨β,hβ⟩ := linear_section (A := ↥(semiharmonicTriples P))
    (B := SemiharmonicTangent M) (E := ↥f.ker) U (tangentClass M) f.ker.subtype hs
  have he (x : f.ker) : jointClass P (β x) = sliceCoordinates M x.val :=
    congrArg (sliceCoordinates M) (hβ x).2
  refine ⟨β,fun x => (hβ x).1,?_⟩
  intro x y h
  change jointClass P (β x) = jointClass P (β y) at h
  rw [he,he] at h
  exact Subtype.ext (sliceCoordinates_injective M h)

/-- Only finite dimensionality of the base tangent is used to pass
from the vertical kernel to the total semiharmonic class space. -/
theorem finite_semiharmonic [CompactSpace X] [T2Space X]
    (M : HitchinConnection P D) : FiniteDimensional ℂ (SemiharmonicTangent M) := by
  let f := tangentProjection M
  obtain ⟨β,hβ,hi⟩ := vertical_section M
  let _ : FiniteDimensional ℂ f.ker := finite_normalized M β hi hβ
  let _ : FiniteDimensional ℂ (BaseTangent j) := finite_base j
  exact finite_of_kernel (E := SemiharmonicTangent M) (F := BaseTangent j) f

end ComplexFiberBundle.Geometry.HodgeVariation.SmoothKernel
end
