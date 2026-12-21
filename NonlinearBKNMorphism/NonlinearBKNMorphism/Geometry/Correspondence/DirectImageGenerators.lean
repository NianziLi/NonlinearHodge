import NonlinearBKNMorphism.Geometry.Correspondence.FrameGenerators

/-!
# Real linear combinations of direct image sections

Vertical vectors differentiate pullbacks from the base to zero. Hence the
bracket test for vertical holomorphic fields is compatible with finite
linear combinations whose real coefficients are smooth on the base.
The resulting generator sections need no auxiliary connection and no
choice of a complex norm on the real fiber model.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian.AdaptedCoordinates

open Coupling Sections LocalField TopologicalSpace Global Filter Set ComplexCoordinates GeometricData
open NonlinearBKNMorphism.Linearization.Curved
open scoped Topology Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232

universe u v w z j

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}

local notation "E" => B × V
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)


variable {θ : AlmostHiggsField P}
  {θbar : (y : X) → antiSpace B →ₗ[ℂ] P.T10 y} {x : X}


open private FrameExpansion.realProjection from
  NonlinearBKNMorphism.Geometry.Correspondence.FrameGenerators

set_option maxHeartbeats 1250000

namespace DirectImage

open Bundle NonlinearHodge.PaperGeometry

local notation "Iℂ" => 𝓘(ℝ,ℂ)

private def action (A : Submodule ℂ (ComplexTangent B V x)) (g : X → ℂ) : A →ₗ[ℝ] ℂ where
  toFun v := tangentAction B V x v.val g
  map_add' a b := by
    simp only [Submodule.coe_add,tangentAction,vr_add,vi_add,map_add]
    ring
  map_smul' r a := by
    rw [← Complex.coe_smul,Submodule.coe_smul]
    simp only [tangentAction,vr_smul,vi_smul,Complex.ofReal_re,Complex.ofReal_im,zero_smul,
      sub_zero,add_zero,map_smul,Complex.real_smul,RingHom.id_apply]
    ring

private theorem eval_regular {g : X → ℂ} {W : (y : X) → P.T10 y}
    (hg : ContMDiffAt IX Iℂ ∞ g x)
    (hw : SmoothComplexAt B V (fun y => (W y).val) x) :
    ContMDiffAt IX Iℂ ∞ (fieldAction B V (fun y => (W y).val) g) x := by
  have eval {a : (y : X) → RealT B V y} (ha : SmoothTangentAt B V a x) :
      ContMDiffAt IX Iℂ ∞ (fun y => scalarD B V g y (a y)) x := by
    have ht := hg.contMDiffAt_tangentMap (X := ⟨x,a x⟩) (m := ∞) (by simp)
    have h := ht.comp (f := fun y => (⟨y,a y⟩ : TangentBundle IX X)) x
      ((ConnectionFields.section_iff a x).mp ha)
    simpa only [trivializationAt_model_space_apply] using! (contMDiffAt_totalSpace_iff.mp h).2
  have h₁ := eval hw.1
  have h₂ := eval hw.2
  have h₃ := h₁.add (((ContinuousLinearMap.mul ℝ ℂ Complex.I).contDiff.contMDiff _).comp x h₂)
  have h₄ := ((ContinuousLinearMap.mul ℝ ℂ (2:ℂ)⁻¹).contDiff.contMDiff _).comp x h₃
  apply h₄.congr_of_eventuallyEq
  filter_upwards with y
  unfold fieldAction tangentAction
  rw [div_eq_inv_mul]
  rfl

omit [FiniteDimensional ℂ B] [FiniteDimensional ℝ V] [T2Space X]
  [SecondCountableTopology X] [IsManifold IX ∞ X] in
private theorem scalar_sum {n : ℕ} (I : Finset (Fin n)) (f : Fin n → X → ℂ)
    (hf : ∀ i, ContMDiffAt IX Iℂ ∞ (f i) x) (r : RealT B V x) :
    scalarD B V (fun y => ∑ i ∈ I, f i y) x r = ∑ i ∈ I, scalarD B V (f i) x r := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,scalarD,mfderiv_const]
    rfl
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    rw [← ih]
    have hs : ContMDiffAt IX Iℂ ∞ (fun y => ∑ j ∈ I, f j y) x :=
      contMDiffAt_finsetSum (f := f) fun j _ => hf j
    exact DFunLike.congr_fun
      (mfderiv_add ((hf i).mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))) r

omit [FiniteDimensional ℂ B] [FiniteDimensional ℝ V] [T2Space X]
  [SecondCountableTopology X] [IsManifold IX ∞ X] in
private theorem action_sum {n : ℕ} (f : Fin n → X → ℂ)
    (hf : ∀ i, ContMDiffAt IX Iℂ ∞ (f i) x) (r : ComplexTangent B V x) :
    tangentAction B V x r (fun y => ∑ i, f i y) = ∑ i, tangentAction B V x r (f i) := by
  simp only [tangentAction,scalar_sum Finset.univ f hf,Finset.mul_sum,← Finset.sum_add_distrib,
    Finset.sum_div]

private theorem action_smul {a : S → ℝ} {g : X → ℂ}
    (ha : ContMDiffAt IB 𝓘(ℝ,ℝ) ∞ a (P.f x))
    (hg : ContMDiffAt IX Iℂ ∞ g x) (r : P.T01 x) :
    tangentAction B V x r.val (fun y => a (P.f y) • g y) =
      a (P.f x) • tangentAction B V x r.val g := by
  let c := Complex.ofRealCLM ∘ a
  have dc : MDifferentiableAt IB Iℂ c (P.f x) :=
    ((Complex.ofRealCLM.contDiff.contMDiff _).comp _ ha).mdifferentiableAt (by simp)
  have dp := (P.smooth x).mdifferentiableAt (by simp)
  have h := ((dc.comp x dp).hasMFDerivAt.mul (hg.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  rw [mfderiv_comp _ dc dp] at h
  have e (v : verticalSpace B V P.f x) :
      scalarD B V (fun y => a (P.f y) • g y) x v.val =
        (a (P.f x) : ℂ) * scalarD B V g x v.val := by
    have hv : mfderiv IX IB P.f x v.val = 0 := v.property
    have hh := DFunLike.congr_fun h v.val
    let M : B →L[ℝ] ℂ := mfderiv IB Iℂ c (P.f x)
    change scalarD B V ((c ∘ P.f) * g) x v.val =
      c (P.f x) * scalarD B V g x v.val +
      g x * M (mfderiv IX IB P.f x v.val) at hh
    erw [hv,map_zero M,mul_zero,add_zero] at hh
    simp only [Complex.real_smul]
    exact hh
  obtain ⟨v,hv⟩ := r.property
  rw [hv]
  change (scalarD B V _ x v.val + Complex.I * scalarD B V _ x (P.J x v).val) / 2 =
    a (P.f x) • ((scalarD B V g x v.val + Complex.I * scalarD B V g x (P.J x v).val) / 2)
  rw [e,e,Complex.real_smul]
  ring

/-- Vertical holomorphicity is preserved under sums with real
coefficients pulled back from the base. -/
theorem fiberwise_sum {n : ℕ} (W : Fin n → (y : X) → P.T10 y) (a : Fin n → S → ℝ)
    (hW : ∀ i, SmoothComplexAt B V (fun y => (W i y).val) x ∧
      P.FiberwiseHolomorphicAt (W i) x)
    (ha : ∀ i, ContMDiffAt IB 𝓘(ℝ,ℝ) ∞ (a i) (P.f x)) :
    P.FiberwiseHolomorphicAt (fun y => ∑ i, a i (P.f y) • W i y) x := by
  intro Z hZ
  choose t ht using fun i => (hW i).2 Z hZ
  refine ⟨∑ i, a i (P.f x) • t i,fun g hg => ?_⟩
  let L := fun y => (∑ i, a i (P.f y) • W i y : P.T10 y).val
  let D₀ := fun y => (Z y).val
  let R := fun i y => (W i y).val
  let f := fun i y => a i (P.f y) • fieldAction B V (R i) g y
  have hr (q : X → ℂ) (y : X) : fieldAction B V L q y =
      ∑ i, a i (P.f y) • fieldAction B V (R i) q y := by
    change action (P.T10 y) q (∑ i, a i (P.f y) • W i y) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul (action (P.T10 y) q) _ _
  have hs (i : Fin n) : ContMDiffAt IX Iℂ ∞ (f i) x :=
    ((ha i).comp x (P.smooth x)).smul (eval_regular hg (hW i).1)
  have he : fieldAction B V L g = fun y => ∑ i, f i y := funext (hr g)
  change action (P.T01 x) g (∑ i, a i (P.f x) • t i) =
    tangentAction B V x (Z x).val (fieldAction B V L g) -
      fieldAction B V L (fieldAction B V D₀ g) x
  rw [he,action_sum f hs,hr,map_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : tangentAction B V x (Z x).val (f i) =
      a i (P.f x) • tangentAction B V x (Z x).val (fieldAction B V (R i) g) :=
    action_smul (ha i) (eval_regular hg (hW i).1) (Z x)
  rw [map_smul,hc,← smul_sub]
  exact congrArg (fun z : ℂ => a i (P.f x) • z) (ht i g hg)

private theorem vr_injective (y : X) :
    Function.Injective (FrameExpansion.realProjection P y) := by
  intro v w h
  change vr v.val = vr w.val at h
  obtain ⟨a,ha⟩ := v.property
  obtain ⟨b,hb⟩ := w.property
  rw [ha,hb] at h
  have e : a = b := Subtype.ext h
  apply Subtype.ext
  rw [ha,hb,e]

private theorem smooth_of_real (W : (y : X) → P.T10 y)
    (h : SmoothTangentAt B V (fun y => vr (W y).val) x) :
    SmoothComplexAt B V (fun y => (W y).val) x := by
  refine ⟨h,?_⟩
  let r := fun y => realVertical P y (W y)
  have hJ := P.smooth_J r x h
  have hn : SmoothTangentAt B V (fun y => -(P.J y (r y)).val) x := by
    unfold SmoothTangentAt
    simp only [map_neg]
    exact hJ.neg
  unfold SmoothTangentAt
  apply hn.congr_of_eventuallyEq
  filter_upwards with y
  obtain ⟨u,hu⟩ := (W y).property
  have he : r y = u := Subtype.ext (by change vr (W y).val = _; rw [hu]; rfl)
  rw [he,hu]
  rfl

end DirectImage

/-- The direct-image statement for local real frames holds on
arbitrary relative complex bundles, without a connection or a
complex scalar action on the typical real model. -/
theorem FrameExpansion.direct_sections (h : FrameExpansion P θ θbar) :
    GeneratorSections P θ θbar := by
  intro s b x hx
  obtain ⟨n,W,a,hW,ha,he⟩ := h.real_expansion s b hx
  let R := fun y => ∑ i, a i (P.f y) • W i y
  have h₁ : ∀ᶠ y in 𝓝 x, realGenerator θ θbar s b y = vr (R y).val := by
    filter_upwards [he] with y hy
    change _ = FrameExpansion.realProjection P y (∑ i, a i (P.f y) • W i y)
    rw [hy,map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul (FrameExpansion.realProjection P y) _ _).symm
  have h₂ : SmoothTangentAt B V (fun y => vr (R y).val) x := by
    unfold SmoothTangentAt
    apply (h.regular s b x hx).congr_of_eventuallyEq
    exact h₁.mono fun y hy => congrArg (chartD B V x y) hy.symm
  obtain ⟨O,hO,ho,hxO⟩ := mem_nhds_iff.mp h₁
  refine ⟨R,DirectImage.smooth_of_real R h₂,DirectImage.fiberwise_sum W a hW ha,
    O,ho,hxO,fun y hy _ => ?_⟩
  exact DirectImage.vr_injective (P := P) y (hO hy)
end NonlinearBKNMorphism.Graphs.Hamiltonian.AdaptedCoordinates
