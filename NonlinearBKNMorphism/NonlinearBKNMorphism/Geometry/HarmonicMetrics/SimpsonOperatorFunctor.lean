import NonlinearBKNMorphism.Geometry.HarmonicMetrics.SimpsonOperatorObject

/-! The admissible flat morphism itself defines the Higgs morphism.
The equality holds on all quotient classes, even for maps between
different fibres, different groups and different harmonic metrics. -/

noncomputable section
open CategoryTheory Filter NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NzLean.NonlinearHarmonicMetrics.Definition515
open NzLean.NonlinearHarmonicMetrics.ConnectedActionPreservesKahlerClass (IsKahler)
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive (Bil transition)
open NzLean.NonlinearHarmonicMetrics.Corollary513 (metricStabilizer)
open NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn
open NzLean.Algebra.RealFormDifferentialExtension
open ComplexFiberBundle.Analysis.HarmonicMaps
open ComplexFiberBundle.Geometry.FlatBundles.PathCover (Total)
open scoped Manifold ContDiff Topology

namespace ComplexFiberBundle.Geometry.HarmonicMetrics.HiggsGerms
open Siu

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6



variable {B : KahlerBase.{0}} (X : ReductiveOfKahlerType B)

namespace Reduction
variable {X} {Y : ReductiveOfKahlerType B} (R : Reduction X) (T : Reduction Y)
    (A : Sheets B) (hr : R.Regular) (ht : T.Regular)
    (F : FlatMorphism X Y) (hF : IsAdmissible F)

theorem fiber_natural (t : X.Total) :
    (T.bundle ht).fiber A (F.onTotal t) = F.ψ ((R.bundle hr).fiber A t) := by
  let s := (X.projection t).as
  let y : X.Y.carrier := (R.bundle hr).fiber A t
  let z : Y.Y.carrier := (T.bundle ht).fiber A (F.onTotal t)
  have hy : X.bracket (B.toPaths.symm (A.lift s (center B s))) y = t :=
    (R.bundle hr).fiber_eq A t
  have hz : Y.bracket (B.toPaths.symm
      (A.lift (Y.projection (F.onTotal t)).as (center B (Y.projection (F.onTotal t)).as))) z =
      F.onTotal t := (T.bundle ht).fiber_eq A _
  rw [F.overBase] at hz
  exact AdmissibleCategory.bracket_injective Y _ (hz.trans (congrArg F.onTotal hy).symm)

def chart {Z : ReductiveOfKahlerType B} (s : B.S.carrier) (y : Z.Y.carrier)
    (u : B.S.model × Z.Y.model) : Z.Total :=
  Z.bracket (B.toPaths.symm (A.lift s u.1)) ((chartAt Z.Y.model y).symm u.2)

include hF in
theorem chart_test (t : X.Total) :
    ChartTest (R.obj A hr).charts (T.obj A ht).charts F.onTotal t := by
  let s := (X.projection t).as
  let y : X.Y.carrier := (R.bundle hr).fiber A t
  let u := chartAt X.Y.model y
  let w := chartAt Y.Y.model (F.ψ y)
  let ψ := writtenInExtChartAt 𝓘(ℂ,X.Y.model) 𝓘(ℂ,Y.Y.model) y F.ψ
  let dψ : X.Y.model →L[ℂ] Y.Y.model := mfderiv 𝓘(ℂ,X.Y.model) 𝓘(ℂ,Y.Y.model) F.ψ y
  let x := (center B s, u y)
  let D := (ContinuousLinearMap.fst ℝ B.S.model X.Y.model).prod
    ((dψ.restrictScalars ℝ).comp (ContinuousLinearMap.snd ℝ B.S.model X.Y.model))
  let g : B.S.model × X.Y.model → B.S.model × Y.Y.model := fun z => (z.1,ψ z.2)
  have hd : HasFDerivAt ψ dψ (u y) :=
    (F.ψ.holomorphic y).hasMFDerivAt.2.hasFDerivAt (by simp)
  have hdg : HasFDerivAt g D x := by
    have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ B.S.model X.Y.model) x :=
      hasFDerivAt_fst
    have hψ : HasFDerivAt ψ dψ x.2 := hd
    have h := hfst.prodMk ((hψ.restrictScalars ℝ).comp x hasFDerivAt_snd)
    exact h
  have he := R.fiber_natural T A hr ht F t
  have hbase := F.overBase t
  have hp v := R.naturality A T hr ht F hF s v y
  refine ⟨g,D,?_,hdg,?_,?_,?_⟩
  · change g x = (center B (Y.projection (F.onTotal t)).as,
      chartAt Y.Y.model (show Y.Y.carrier from (T.bundle ht).fiber A (F.onTotal t)) ((T.bundle ht).fiber A (F.onTotal t)))
    rw [he,hbase]
    change (center B s,w (F.ψ (u.symm (u y)))) = (center B s,w (F.ψ y))
    rw [u.left_inv (mem_chart_source _ _)]
  · change ∀ᶠ z in 𝓝 x, F.onTotal (chart (Z:=X) A s y z) =
      chart (Z:=Y) A (Y.projection (F.onTotal t)).as ((T.bundle ht).fiber A (F.onTotal t)) (g z)
    rw [he,hbase]
    have hu : ContinuousAt (fun z : B.S.model × X.Y.model => F.ψ (u.symm z.2)) x := by
      have hc : ContinuousAt u.symm x.2 := u.symm.continuousAt (u.map_source (mem_chart_source _ _))
      exact ((F.ψ.holomorphic _).continuousAt.comp hc).comp continuousAt_snd
    have h₀ : F.ψ (u.symm x.2) ∈ w.source := by
      change F.ψ (u.symm (u y)) ∈ _
      rw [u.left_inv (mem_chart_source _ _)]
      exact mem_chart_source _ _
    filter_upwards [hu.eventually (w.open_source.eventually_mem h₀)] with z hz
    change Y.bracket (B.toPaths.symm (A.lift s z.1)) (F.ψ (u.symm z.2)) =
      Y.bracket (B.toPaths.symm (A.lift s z.1)) (w.symm (w (F.ψ (u.symm z.2))))
    rw [w.left_inv hz]
  · intro v
    change D (dolbeaultGraphComplexStructure (fun b => (R.bundle hr).fields (R.form A) s b y) v) =
      dolbeaultGraphComplexStructure (fun b => (T.bundle ht).fields (T.form A)
        (Y.projection (F.onTotal t)).as b ((T.bundle ht).fiber A (F.onTotal t))) (D v)
    rw [he,hbase]
    exact productDerivative_maps_dolbeaultGraph dψ
      (fun b => (R.bundle hr).fields (R.form A) s b y)
      (fun b => (T.bundle ht).fields (T.form A) s b (F.ψ y)) (fun b => (hp b).1) v
  · intro v
    change D (0,(R.bundle hr).theta (R.form A) s v y) =
      (0,(T.bundle ht).theta (T.form A) (Y.projection (F.onTotal t)).as v
        ((T.bundle ht).fiber A (F.onTotal t)))
    rw [he,hbase]
    exact Prod.ext rfl (hp v).2

def lift (hF : IsAdmissible F) : R.obj A hr ⟶ T.obj A ht :=
  ⟨F.onTotal,fun t => congrArg FundamentalGroupoid.as (F.overBase t),R.chart_test T A hr ht F hF⟩

end Reduction

variable (A : Sheets B) (R : ∀ X : ReductiveOfKahlerType B, Reduction X)
    (hs : ∀ X, (R X).Regular)

def simpsonFunctor : ReductiveOfKahlerType B ⥤ Object B where
  obj X := (R X).obj A (hs X)
  map {X Y} F := (R X).lift (R Y) A (hs X) (hs Y) F.val F.property
  map_id X := by
    apply Hom.ext
    intro x
    exact Quot.inductionOn (show X.Total from x) fun _ => rfl
  map_comp F G := by
    apply Hom.ext
    intro x
    exact Quot.inductionOn x fun _ => rfl

instance : (simpsonFunctor A R hs).Faithful where
  map_injective {X Y F G} h := by
    apply Subtype.ext
    apply AdmissibleCategory.onTotal_injective X Y
    exact congrArg (fun g : (R X).obj A (hs X) ⟶ (R Y).obj A (hs Y) => Hom.map g) h

theorem faithful_simpson :
    (simpsonFunctor A R hs).Faithful ∧
    (∀ X, (simpsonFunctor A R hs).obj X = (R X).obj A (hs X)) ∧
    ∀ {X Y : ReductiveOfKahlerType B} (F : X ⟶ Y) (t : X.Total),
      Hom.map ((simpsonFunctor A R hs).map F) t = F.val.onTotal t :=
  ⟨inferInstance,fun _ => rfl,fun _ _ => rfl⟩

end ComplexFiberBundle.Geometry.HarmonicMetrics.HiggsGerms
end
