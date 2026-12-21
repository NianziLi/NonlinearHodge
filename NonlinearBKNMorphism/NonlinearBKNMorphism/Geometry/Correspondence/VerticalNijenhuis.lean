import NonlinearBKNMorphism.Geometry.Correspondence.FiberLinearCoordinates
import NonlinearBKNMorphism.Geometry.Correspondence.VerticalModel
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# The vertical Nijenhuis tensor in real product coordinates

Test the involutive vertical (1,0) distribution on the lifts of constant
fiber vectors and on real linear coordinate functions. The real and
imaginary parts of the scalar bracket give the two components of a
single (1,0) vector. Their relation is the vertical Nijenhuis identity.
-/

noncomputable section
open Filter Set TopologicalSpace
open scoped Manifold Topology ContDiff

namespace ComplexFiberBundle.Geometry.ComplexBundles.ProductPatch

open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21

set_option maxHeartbeats 800000

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  (p : ProductPatch P) {y : X}

local notation "E" => B × V
local notation "Iₓ" => 𝓘(ℝ,B × V)

private def graphAxis (v : V) (y : X) : P.T10 y :=
  let a := p.vertLift y v
  ⟨vec a.val (-(P.J y a).val),a,rfl⟩

private theorem graph_smooth (hy : y ∈ p.c.source) (v : V) :
    SmoothComplexAt B V (fun t => (p.graphAxis v t).val) y := by
  have h := p.smoothVert hy v
  have hJ := P.smooth_J (fun t => p.vertLift t v) y h
  refine ⟨h,?_⟩
  change SmoothTangentAt B V (fun t => -(P.J t (p.vertLift t v)).val) y
  unfold SmoothTangentAt
  simp only [map_neg]
  exact hJ.neg

private theorem graph_action (hy : y ∈ p.c.source) (v : V)
    {f : E → ℂ} {g : X → ℂ} (he : g =ᶠ[𝓝 y] f ∘ p.c)
    (hf : DifferentiableAt ℝ f (p.c y)) :
    tangentAction B V y (p.graphAxis v y).val g =
      (fderiv ℝ f (p.c y) (0,v) - Complex.I * fderiv ℝ f (p.c y) (0,p.modelJ (p.c y) v)) / 2 := by
  have h := he.mfderiv_eq (I := Iₓ) (I' := 𝓘(ℝ,ℂ))
  have hc := (p.forward.contMDiffAt (p.c.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  rw [mfderiv_comp y hf.mdifferentiableAt hc,mfderiv_eq_fderiv] at h
  have hd (a : RealT B V y) : scalarD B V g y a =
      fderiv ℝ f (p.c y) (mfderiv Iₓ Iₓ p.c y a) := DFunLike.congr_fun h a
  change (scalarD B V g y (p.vertLift y v).val +
      Complex.I * scalarD B V g y (-(P.J y (p.vertLift y v)).val)) / 2 = _
  erw [map_neg,hd,hd,p.vertLift_coord hy,p.modelJ_apply hy,mul_neg,sub_eq_add_neg]

private theorem graph_linear (hy : y ∈ p.c.source) (v : V) (ℓ : V →L[ℝ] ℝ) :
    let r := Complex.ofRealCLM.comp (ℓ.comp (ContinuousLinearMap.snd ℝ B V))
    tangentAction B V y (p.graphAxis v y).val (r ∘ p.c) =
      ((ℓ v : ℂ) - Complex.I * ℓ (p.modelJ (p.c y) v)) / 2 := by
  let r := Complex.ofRealCLM.comp (ℓ.comp (ContinuousLinearMap.snd ℝ B V))
  have h := p.graph_action hy v EventuallyEq.rfl r.differentiableAt
  rw [r.hasFDerivAt.fderiv] at h
  exact h

private theorem graph_second (hy : y ∈ p.c.source)
    (hd : DifferentiableAt ℝ p.modelJ (p.c y)) (v w : V) (ℓ : V →L[ℝ] ℝ) :
    let r := Complex.ofRealCLM.comp (ℓ.comp (ContinuousLinearMap.snd ℝ B V))
    fieldAction B V (fun t => (p.graphAxis v t).val)
      (fieldAction B V (fun t => (p.graphAxis w t).val) (r ∘ p.c)) y =
        ((-(Complex.I * ℓ (fderiv ℝ p.modelJ (p.c y) (0,v) w))) / 2 -
          Complex.I * ((-(Complex.I * ℓ (fderiv ℝ p.modelJ (p.c y) (0,p.modelJ (p.c y) v) w))) / 2)) / 2 := by
  let r := Complex.ofRealCLM.comp (ℓ.comp (ContinuousLinearMap.snd ℝ B V))
  let L := Complex.ofRealCLM.comp (ℓ.comp (ContinuousLinearMap.apply ℝ V w))
  let f : E → ℂ := fun z => (2 : ℂ)⁻¹ * ((ℓ w : ℂ) - Complex.I * L (p.modelJ z))
  have he : fieldAction B V (fun t => (p.graphAxis w t).val) (r ∘ p.c) =ᶠ[𝓝 y]
      f ∘ p.c := by
    filter_upwards [p.c.open_source.mem_nhds hy] with z hz
    have h := p.graph_linear hz w ℓ
    dsimp only at h
    rw [div_eq_inv_mul] at h
    exact h
  have hL := L.hasFDerivAt.comp (p.c y) hd.hasFDerivAt
  have hf := ((hL.const_mul Complex.I).const_sub (ℓ w : ℂ)).const_mul ((2 : ℂ)⁻¹)
  have h := p.graph_action hy v he (show DifferentiableAt ℝ f (p.c y) from
    hf.differentiableAt)
  have hd' (a : E) : fderiv ℝ f (p.c y) a =
      (-(Complex.I * ℓ (fderiv ℝ p.modelJ (p.c y) a w))) / 2 := by
    have hr := DFunLike.congr_fun hf.fderiv a
    rw [div_eq_inv_mul]
    exact hr
  rw [hd',hd'] at h
  exact h

private theorem real_imag_bracket {a b c d e f : ℝ}
    (h : ((a : ℂ) - Complex.I * b) / 2 =
      ((-(Complex.I * c)) / 2 - Complex.I * ((-(Complex.I * d)) / 2)) / 2 -
      ((-(Complex.I * e)) / 2 - Complex.I * ((-(Complex.I * f)) / 2)) / 2) :
    d - f = -(a + a) ∧ e - c = -(b + b) := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  norm_num [Complex.div_re,Complex.div_im,Complex.normSq_apply] at hr hi
  constructor <;> linarith

private theorem nijenhuis_at (hy : y ∈ p.c.source) (v w : V) :
    let J := p.modelJ (p.c y)
    let D := fderiv ℝ p.modelJ (p.c y)
    D (0,J v) w - D (0,J w) v + J (D (0,w) v - D (0,v) w) = 0 := by
  let J := p.modelJ (p.c y)
  let D := fderiv ℝ p.modelJ (p.c y)
  have hd : DifferentiableAt ℝ p.modelJ (p.c y) :=
    (p.modelJ_smooth.contDiffAt
      (p.c.open_target.mem_nhds (p.c.map_source hy))).differentiableAt (by simp)
  obtain ⟨t,ht⟩ := P.integrable (p.graphAxis v) (p.graphAxis w) y
    (p.graph_smooth hy v) (p.graph_smooth hy w)
  obtain ⟨a,ha⟩ := t.property
  obtain ⟨u,hu⟩ := (p.vertLift_bijective hy).surjective a
  have eq : t.val = (p.graphAxis u y).val := by
    rw [ha,← hu]; rfl
  let A := D (0,J v) w - D (0,J w) v
  let T := D (0,w) v - D (0,v) w
  have hb (ℓ : V →L[ℝ] ℝ) :
      ℓ A = -(ℓ u + ℓ u) ∧ ℓ T = -(ℓ (J u) + ℓ (J u)) := by
    let r := Complex.ofRealCLM.comp (ℓ.comp (ContinuousLinearMap.snd ℝ B V))
    have hs : ContMDiffAt Iₓ 𝓘(ℝ,ℂ) ∞ (r ∘ p.c) y :=
      (r.contDiff.contMDiff _).comp y (p.forward.contMDiffAt (p.c.open_source.mem_nhds hy))
    have h := ht (r ∘ p.c) hs
    rw [eq] at h
    have hc := (p.graph_linear hy u ℓ).symm.trans
      (h.trans (congrArg₂ (· - ·) (p.graph_second hy hd v w ℓ) (p.graph_second hy hd w v ℓ)))
    unfold A T
    rw [map_sub,map_sub]
    exact real_imag_bracket hc
  have hr : A = -(u + u) := by
    apply sub_eq_zero.mp
    apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
    intro ℓ
    rw [map_sub,map_neg,map_add,(hb ℓ).1,sub_self]
  have hi : T = -(J u + J u) := by
    apply sub_eq_zero.mp
    apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
    intro ℓ
    rw [map_sub,map_neg,map_add,(hb ℓ).2,sub_self]
  change A + J T = 0
  have h : J (J u) = -u := p.modelJ_square (p.c.map_source hy) u
  rw [hr,hi,map_neg,map_add,h]
  abel

/-- On the entire coordinate target the vertical Nijenhuis tensor of
the transported relative complex structure vanishes. -/
theorem modelJ_nijenhuis {z : E} (hz : z ∈ p.c.target) (v w : V) :
    NonlinearBKNMorphism.FiberNewlander.verticalNijenhuis p.modelJ z v w = 0 := by
  have h := p.nijenhuis_at (p.c.map_target hz) v w
  rw [p.c.right_inv hz] at h
  exact h

end ComplexFiberBundle.Geometry.ComplexBundles.ProductPatch
