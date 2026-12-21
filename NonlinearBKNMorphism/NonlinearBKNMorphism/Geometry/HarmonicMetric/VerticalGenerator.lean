import NonlinearBKNMorphism.Geometry.HarmonicMetric.VerticalLift
import NonlinearBKNMorphism.Geometry.Correspondence.FieldGeometry

/-!
# Vertical Higgs generators in adapted coordinates

In the normalized holomorphic frame the difference of the Higgs and
conjugate coefficients is twice the intrinsic generator. Both terms
are smooth and holomorphic on each fiber of the whole chart.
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
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Definition42

namespace NonlinearBKNMorphism.HarmonicMetric.VerticalDet

open Graphs Graphs.ComplexCoordinates Bochner

set_option maxHeartbeats 1000000

universe u v w z
variable {B E : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y} {D : QuotientDbar P}

local notation "IB" => 𝓘(ℝ,B)
local notation "IR" => 𝓘(ℝ,B × E)
local instance generatorBase : IsManifold IB ∞ S := realBaseSmooth B S

variable (C : BaseCover (dolbeaultJ P D)) (hC : C.toCover.Smooth) (i : X)
  (θ : AlmostHiggsField P) (θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x)
  {y : B × E}

/-- The real generator in fiber coordinates for a constant base direction. -/
def generatorCoeff (v : B) (y : B × E) : E :=
  let c := C.product hC i
  let a := fun x => Linearization.baseD c.d.symm (c.d (P.f x)) v
  c.components (fun x => θ.field x (a x)) y -
    c.components (fun x => θbar x (baseBar (a x))) y

theorem generatorCoeff_eq (hy : y ∈ (C.atPoint i).e.target) (v : B) :
    generatorCoeff C hC i θ θbar v y =
      (2 : ℝ) • (C.product hC i).frame ((C.atPoint i).e.map_target hy)
        (Graphs.Hamiltonian.intrinsic θ θbar ((C.atPoint i).e.symm y)
          (Linearization.baseD (C.product hC i).d.symm y.1 v)) := by
  let c := C.product hC i
  let x := c.c.symm y
  have hx : x ∈ c.c.source := c.c.map_target hy
  have ex : c.c x = y := c.c.right_inv hy
  have h : c.d (P.f x) = y.1 := (c.over _ hx).2.symm.trans (congrArg Prod.fst ex)
  let a := fun x => Linearization.baseD c.d.symm (c.d (P.f x)) v
  have ef (U : (q : X) → P.T10 q) : c.components U y = c.frame hx (U x) :=
    (congrArg (c.components U) ex.symm).trans (c.components_frame U hx)
  change c.components (fun q => θ.field q (a q)) y -
    c.components (fun q => θbar q (baseBar (a q))) y =
    (2 : ℝ) • c.frame hx (Graphs.Hamiltonian.intrinsic θ θbar x
      (Linearization.baseD c.d.symm y.1 v))
  rw [ef, ef, Graphs.Hamiltonian.intrinsic, map_smul, map_sub, ← Complex.coe_smul,
    Complex.ofReal_ofNat, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, ← h]

/-- A smooth vertical field induced by a projectable direction is
fiberwise holomorphic if it preserves the antiholomorphic distribution. -/
private theorem components_regular (c : ProductChart P E) {x : X} (hx : x ∈ c.c.source)
    (F : (q : X) → B → P.T10 q) (a : S → B)
    (hF : SmoothComplexAt B E (fun q => (F q (a (P.f q))).val) x)
    (hA : PreservesAnti P (fun q b => (P.T01 q).mkQ (F q b).val)) :
    let f := c.components (fun q => F q (a (P.f q)))
    ContDiffAt ℝ ∞ f (c.c x) ∧
      DifferentiableAt ℂ (fun z => f ((c.c x).1,z)) (c.c x).2 := by
  let U := fun q => F q (a (P.f q))
  have d := c.components_smooth U hx hF
  have hb := hA x a (fun q => (U q).val) hF (Eventually.of_forall fun _ => rfl)
  refine ⟨d, (c.relative_of_bracket hx (d.differentiableAt (by simp))
    (L := fun q => (U q).val) ?_ hb).fiber⟩
  filter_upwards [c.c.open_source.mem_nhds hx] with q hq
  exact (c.components_frame U hq).symm

private theorem generatorCoeff_regular_aux (hb : SmoothConjugateField P θbar)
    (hθ : PreservesAnti P (fun x b => (P.T01 x).mkQ (θ.field x b).val) ∨
      (realHiggs P θ).Integrable C.toCover)
    (hU : PreservesAnti P (fun x b => (P.T01 x).mkQ (θbar x (baseBar b)).val))
    (hy : y ∈ (C.atPoint i).e.target) (v : B) :
    ContDiffAt ℝ ∞ (generatorCoeff C hC i θ θbar v) y ∧
    DifferentiableAt ℂ (fun z => generatorCoeff C hC i θ θbar v (y.1,z)) y.2 := by
  let c := C.product hC i
  let x := c.c.symm y
  have hx : x ∈ c.c.source := c.c.map_target hy
  have hs := (c.over x hx).1
  let a : S → B := fun s => Linearization.baseD c.d.symm (c.d s) v
  have h : ContMDiffAt IR IB ∞
      (fun q => chartVector ℂ B (P.f x) (P.f q) (a (P.f q))) x := by
    apply smooth_base_input (e := c.d.symm) (d := c.d) (c.baseAt hs)
      (c.invBaseAt (c.d.map_source hs)) _ _ v
    · filter_upwards [c.d.open_source.mem_nhds hs] with s hs' using c.d.left_inv hs'
    · filter_upwards [c.d.open_source.mem_nhds hs] with s hs'
      exact (c.invBaseAt (c.d.map_source hs')).mdifferentiableAt (by simp)
  have hI : ContMDiffAt IR IB ∞ (fun q =>
      inChartD ℂ (chartAt B (P.f x)) (P.f q) (Complex.I • a (P.f q))) x := by
    simp only [map_smul]
    let R : B →L[ℝ] B := (Complex.I • ContinuousLinearMap.id ℂ B).restrictScalars ℝ
    have dR : ContMDiffAt IB IB ∞ R (chartVector ℂ B (P.f x) (P.f x) (a (P.f x))) :=
      contMDiffAt_iff_contDiffAt.mpr R.contDiff.contDiffAt
    exact dR.comp x h
  have h₁ : SmoothBaseAt B E P.f (fun q => incl10 (a (P.f q))) x := by
    refine ⟨P.f x,mem_chart_source _ _,h,?_⟩
    change ContMDiffAt _ _ _ (fun q => inChartD ℂ (chartAt B (P.f x)) (P.f q)
      (-(Complex.I • a (P.f q)))) _
    simp only [map_neg]
    exact hI.neg
  have h₂ : SmoothBaseAt B E P.f (fun q => (baseBar (a (P.f q))).val) x :=
    ⟨P.f x,mem_chart_source _ _,h,hI⟩
  have hu := components_regular c hx (fun q b => θbar q (baseBar b)) a
    (hb _ _ h₂) hU
  have ex : c.c x = y := c.c.right_inv hy
  rw [ex] at hu
  let T := c.components (fun q => θ.field q (a (P.f q)))
  have ht : ContDiffAt ℝ ∞ T (c.c x) :=
    c.components_smooth (fun q => θ.field q (a (P.f q))) hx (θ.smooth _ _ h₁)
  rw [ex] at ht
  refine ⟨ht.sub hu.1, DifferentiableAt.sub (f := fun z => T (y.1,z)) ?_ hu.2⟩
  rcases hθ with hθ|hθ
  · have hT := components_regular c hx (fun q b => θ.field q b) a
      (θ.smooth _ _ h₁) hθ
    rw [ex] at hT
    exact hT.2
  · have dT : DifferentiableAt ℂ T y := by
      have d := hθ.hol i (P.f i) y hy (C.projects i _ ((C.atPoint i).e.map_target hy)).1 v
      refine d.snd.congr_of_eventuallyEq ?_
      filter_upwards [(C.atPoint i).e.open_target.eventually_mem hy] with p hp
      refine Eq.trans ?_ (congrArg Prod.snd (C.field_eq (θ := θ) hC i hp v).symm)
      change T p = C.higgsCoeff hC i θ p v
      rw [C.expression hC i hp]
      have e := (c.over _ (c.c.map_target hp)).2
      rw [c.c.right_inv hp] at e
      unfold T ProductChart.components
      dsimp only [a]
      rw [← e]
      rfl
    have inj : DifferentiableAt ℂ (fun z : E => (y.1,z)) y.2 :=
      (differentiableAt_const _).prodMk differentiableAt_id
    change DifferentiableAt ℂ (T ∘ (fun z : E => (y.1,z))) y.2
    exact dT.comp y.2 inj

theorem generatorCoeff_regular (hb : SmoothConjugateField P θbar)
    (hθ : PreservesAnti P (fun x b => (P.T01 x).mkQ (θ.field x b).val))
    (hU : PreservesAnti P (fun x b => (P.T01 x).mkQ (θbar x (baseBar b)).val))
    (hy : y ∈ (C.atPoint i).e.target) (v : B) :
    ContDiffAt ℝ ∞ (generatorCoeff C hC i θ θbar v) y ∧
    DifferentiableAt ℂ (fun z => generatorCoeff C hC i θ θbar v (y.1,z)) y.2 :=
  generatorCoeff_regular_aux C hC i θ θbar hb (.inl hθ) hU hy v

/-- Integrability of the original Higgs tensor supplies holomorphicity
of the first term without a separate bracket test on that field. -/
theorem generatorCoeff_regular_of_integrable (hb : SmoothConjugateField P θbar)
    (hθ : (realHiggs P θ).Integrable C.toCover)
    (hU : PreservesAnti P (fun x b => (P.T01 x).mkQ (θbar x (baseBar b)).val))
    (hy : y ∈ (C.atPoint i).e.target) (v : B) :
    ContDiffAt ℝ ∞ (generatorCoeff C hC i θ θbar v) y ∧
    DifferentiableAt ℂ (fun z => generatorCoeff C hC i θ θbar v (y.1,z)) y.2 :=
  generatorCoeff_regular_aux C hC i θ θbar hb (.inr hθ) hU hy v

end NonlinearBKNMorphism.HarmonicMetric.VerticalDet
