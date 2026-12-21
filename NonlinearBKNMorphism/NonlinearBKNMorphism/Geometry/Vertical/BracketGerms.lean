import NonlinearBKNMorphism.Geometry.Vertical.BracketProjection
import NonlinearBKNMorphism.Geometry.HarmonicMetric.AxisAnti

/-!
# The bracket of arbitrary complex tangent germs

The same normalization as in the original BracketIn definition is used.
We work in smooth product coordinates and check the defining action on
all smooth scalar germs.
-/

noncomputable section
open Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections

namespace NonlinearBKNMorphism.Vertical.Native
open Linearization Linearization.Curved

set_option maxHeartbeats 900000

universe u v w z
variable {B V W : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {u : SmoothSection B V P.f}


local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)
local notation "IW" => 𝓘(ℝ,B × W)

variable [IsScalarTower ℝ ℂ W]


open Complex Graphs.Hamiltonian
open private HolomorphicAxes.pairAct HolomorphicAxes.pair_grad
  HolomorphicAxes.pair_commutator from NonlinearBKNMorphism.Geometry.HarmonicMetric.AxisAnti

variable (C : ProductChart P W) {x : X} {t : B × W}

def pushT (a : (q : X) → RealT B V q) (t : B × W) : B × W :=
  mfderiv IX IW C.c (C.c.symm t) (a (C.c.symm t))

omit [IsScalarTower ℝ ℂ W] in
theorem pushT_chart (h : x ∈ C.c.source) (a : (q : X) → RealT B V q) :
    pushT C a (C.c x) = mfderiv IX IW C.c x (a x) := by
  unfold pushT
  rw [C.c.left_inv h]

omit [IsScalarTower ℝ ℂ W] in
theorem pushT_diff (h : x ∈ C.c.source) {a : (q : X) → RealT B V q}
    (ha : SmoothTangentAt B V a x) : DifferentiableAt ℝ (pushT C a) (C.c x) := by
  have d := (tangent_eval (C.chartAt h) ha).comp_of_eq
    (C.invAt (C.c.map_source h)) (C.c.left_inv h)
  exact (contMDiffAt_iff_contDiffAt.mp d).differentiableAt (by simp)

omit [IsScalarTower ℝ ℂ W] in
theorem chart_inverse (h : x ∈ C.c.source) :
    Function.Bijective (mfderiv IX IW C.c x) := by
  have hi := (C.invAt (C.c.map_source h)).mdifferentiableAt (by simp)
  have hd := (C.chartAt h).mdifferentiableAt (by simp)
  constructor
  · have e : C.c.symm ∘ C.c =ᶠ[𝓝 x] id := by
      filter_upwards [C.c.open_source.mem_nhds h] with y hy
      exact C.c.left_inv hy
    have de := e.mfderiv_eq (I := IX) (I' := IX)
    rw [mfderiv_comp _ hi hd,mfderiv_id] at de
    exact Function.LeftInverse.injective (g := mfderiv IW IX C.c.symm (C.c x))
      (fun b => DFunLike.congr_fun de b)
  · have e : C.c ∘ C.c.symm =ᶠ[𝓝 (C.c x)] id := by
      filter_upwards [C.c.open_target.mem_nhds (C.c.map_source h)] with y hy
      exact C.c.right_inv hy
    have de := e.mfderiv_eq (I := IW) (I' := IW)
    rw [mfderiv_comp _ ((C.chartAt (C.c.map_target (C.c.map_source h))).mdifferentiableAt
        (by simp)) hi,mfderiv_id,C.c.left_inv h] at de
    exact fun b => ⟨_,DFunLike.congr_fun de b⟩

variable (A L : (q : X) → ComplexTangent B V q)
local notation "R₀" a:max => pushT C (fun y => vr (a y))
local notation "J₀" a:max => pushT C (fun y => vi (a y))

omit [IsScalarTower ℝ ℂ W] in
private theorem act_chart (h : x ∈ C.c.source) {g : X → ℂ} {f : B × W → ℂ}
    (he : g =ᶠ[𝓝 x] f ∘ C.c) (hf : DifferentiableAt ℝ f (C.c x)) :
    fieldAction B V A g x = HolomorphicAxes.pairAct (R₀ A) (J₀ A) f (C.c x) := by
  rw [fieldAction,C.action_coord h he hf,HolomorphicAxes.pairAct,div_eq_inv_mul,
    pushT_chart C h,pushT_chart C h]

omit [IsScalarTower ℝ ℂ W] in
private theorem act_nested (h : x ∈ C.c.source) (hL : SmoothComplexAt B V L x)
    {g : X → ℂ} (hg : ContMDiffAt IX 𝓘(ℝ,ℂ) ∞ g x) :
    fieldAction B V A (fieldAction B V L g) x =
      HolomorphicAxes.pairAct (R₀ A) (J₀ A)
        (HolomorphicAxes.pairAct (R₀ L) (J₀ L) (g ∘ C.c.symm)) (C.c x) := by
  have d := contMDiffAt_iff_contDiffAt.mp
    (hg.comp_of_eq (C.invAt (C.c.map_source h)) (C.c.left_inv h))
  refine act_chart C A h ?_ (HolomorphicAxes.pair_grad d
    (pushT_diff C h hL.1) (pushT_diff C h hL.2)).1
  have dn := (d.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
  filter_upwards [C.c.open_source.mem_nhds h, (C.c.continuousAt h).eventually dn] with q hq dq
  apply act_chart C L hq _ (dq.differentiableAt (by simp))
  filter_upwards [C.c.open_source.mem_nhds hq] with r hr
  exact (congrArg g (C.c.left_inv hr)).symm

/-- The defining equation of BracketIn without a restriction on its value. -/
def IsCommutator (x : X) (b : ComplexTangent B V x) : Prop :=
  ∀ g : X → ℂ, ContMDiffAt IX 𝓘(ℝ,ℂ) ∞ g x →
    tangentAction B V x b g =
      fieldAction B V A (fieldAction B V L g) x - fieldAction B V L (fieldAction B V A g) x

omit [IsScalarTower ℝ ℂ W] in
theorem commutator_chart (h : x ∈ C.c.source)
    (hA : SmoothComplexAt B V A x) (hL : SmoothComplexAt B V L x) :
    ∃ b : ComplexTangent B V x, IsCommutator A L x b ∧
      mfderiv IX IW C.c x (vr b) = bracketRe (E := B × W) (R₀ A) (J₀ A) (R₀ L) (J₀ L) (C.c x) ∧
      mfderiv IX IW C.c x (vi b) = bracketIm (E := B × W) (R₀ A) (J₀ A) (R₀ L) (J₀ L) (C.c x) := by
  obtain ⟨r,hr⟩ := (chart_inverse C h).2 (bracketRe (E := B × W) (R₀ A) (J₀ A) (R₀ L) (J₀ L) (C.c x))
  obtain ⟨i,hi⟩ := (chart_inverse C h).2 (bracketIm (E := B × W) (R₀ A) (J₀ A) (R₀ L) (J₀ L) (C.c x))
  refine ⟨vec r i,?_,hr,hi⟩
  intro g hg
  have d := contMDiffAt_iff_contDiffAt.mp
    (hg.comp_of_eq (C.invAt (C.c.map_source h)) (C.c.left_inv h))
  have he : g =ᶠ[𝓝 x] (g ∘ C.c.symm) ∘ C.c := by
    filter_upwards [C.c.open_source.mem_nhds h] with y hy
    exact (congrArg g (C.c.left_inv hy)).symm
  rw [act_nested C A L h hL hg, act_nested C L A h hA hg, C.action_coord h he
    (d.differentiableAt (by simp))]
  change (fderiv ℝ (g ∘ C.c.symm) (C.c x) (mfderiv IX IW C.c x r) +
    I * fderiv ℝ (g ∘ C.c.symm) (C.c x) (mfderiv IX IW C.c x i)) / 2 = _
  rw [hr,hi]
  exact HolomorphicAxes.pair_commutator d (pushT_diff C h hA.1) (pushT_diff C h hA.2)
    (pushT_diff C h hL.1) (pushT_diff C h hL.2)


omit [IsScalarTower ℝ ℂ W] in
theorem commutator_unique (h : x ∈ C.c.source)
    {b b' : ComplexTangent B V x} (hb : IsCommutator A L x b)
    (hb' : IsCommutator A L x b') : b = b' := by
  let D := mfderiv IX IW C.c x
  have e (ℓ : (B × W) →L[ℝ] ℝ) :
      ℓ (D (vr b)) = ℓ (D (vr b')) ∧ ℓ (D (vi b)) = ℓ (D (vi b')) := by
    let f := Complex.ofRealCLM.comp ℓ
    have df : ContMDiffAt IX 𝓘(ℝ,ℂ) ∞ (f ∘ C.c) x :=
      (contMDiffAt_iff_contDiffAt.mpr f.contDiff.contDiffAt).comp x (C.chartAt h)
    have eq := (hb _ df).trans (hb' _ df).symm
    rw [C.action_coord h EventuallyEq.rfl f.differentiableAt,
      C.action_coord h EventuallyEq.rfl f.differentiableAt,f.fderiv] at eq
    have e' : ((ℓ (D (vr b)) : ℝ) : ℂ) + I * (ℓ (D (vi b)) : ℂ) =
        (ℓ (D (vr b')) : ℂ) + I * (ℓ (D (vi b')) : ℂ) :=
      (div_left_inj₀ (by norm_num : (2:ℂ) ≠ 0)).mp eq
    exact ⟨by simpa using congrArg Complex.re e',by simpa using congrArg Complex.im e'⟩
  have hsep (u v : B × W) (e : ∀ ℓ : (B × W) →L[ℝ] ℝ, ℓ u = ℓ v) : u = v :=
    (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr e
  apply vec_ext
  · apply (chart_inverse C h).1
    change (D (vr b) : B × W) = D (vr b')
    exact hsep _ _ (fun ℓ => (e ℓ).1)
  · apply (chart_inverse C h).1
    change (D (vi b) : B × W) = D (vi b')
    exact hsep _ _ (fun ℓ => (e ℓ).2)

end NonlinearBKNMorphism.Vertical.Native
