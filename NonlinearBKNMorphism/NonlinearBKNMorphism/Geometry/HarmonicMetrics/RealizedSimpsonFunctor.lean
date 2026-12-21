import NonlinearBKNMorphism.Geometry.HarmonicMetrics.SimpsonOperatorFunctor
import NonlinearBKNMorphism.Geometry.HarmonicMetric.SimpsonChartMorphism

/-! For a holomorphic-atlas realization of each operator pair,
the same map is a holomorphic Higgs morphism in the ordinary
manifold category. No compatibility choices on arrows are needed. -/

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

namespace Realized
open SimpsonRealization (Realization totalMap totalMap_mk totalMap_over totalMap_higgs_at)

variable (A : Sheets B) (R : ∀ X : ReductiveOfKahlerType B, Reduction X)
    (hR : ∀ X, (R X).Regular)

def atlas : SimpsonRealization.Sheets B B.S.carrier :=
  ⟨fun s z => B.toPaths.symm (A.lift s z),center B⟩

/-- A presented suspension equipped with a chosen holomorphic-atlas
realization of its operator pair. Arrows are all admissible maps
between the underlying suspensions, independently of the choices. -/
structure Endpoint where
  base : ReductiveOfKahlerType B
  model : Realization (atlas A) base
    (((R base).bundle (hR base)).fields ((R base).form A))
    (((R base).bundle (hR base)).theta ((R base).form A))

instance : Category.{0} (Endpoint A R hR) where
  Hom X Y := X.base ⟶ Y.base
  id X := 𝟙 X.base
  comp F G := F ≫ G
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def morphism {X Y : Endpoint A R hR} (F : X ⟶ Y) :
    HiggsMorphisms.Hom X.model.obj Y.model.obj := by
  have h s v y := (R X.base).naturality A (R Y.base) (hR X.base) (hR Y.base)
    F.val F.property s v y
  have hg := totalMap_higgs_at X.model Y.model F.val
    (fun s v y => (h s v y).1) (fun s v y => (h s v y).2)
  exact ⟨⟨totalMap X.model Y.model F.val,fun x => (hg x).1⟩,
    totalMap_over X.model Y.model F.val,fun x => (hg x).2⟩

def realizedFunctor : Endpoint A R hR ⥤ HiggsMorphisms.Object B.S where
  obj X := X.model.obj
  map F := morphism A R hR F
  map_id X := by
    apply HiggsMorphisms.Hom.ext
    intro x
    obtain ⟨t,rfl⟩ := X.model.e.surjective x
    change totalMap X.model X.model (AdmissibleCategory.identity X.base) (X.model.e t) = X.model.e t
    simp only [totalMap,Function.comp_apply,Equiv.symm_apply_apply]
    exact Quot.inductionOn t fun _ => rfl
  map_comp {X Y Z} F G := by
    apply HiggsMorphisms.Hom.ext
    intro x
    obtain ⟨t,rfl⟩ := X.model.e.surjective x
    change totalMap X.model Z.model (F ≫ G).val (X.model.e t) =
      totalMap Y.model Z.model G.val (totalMap X.model Y.model F.val (X.model.e t))
    simp only [totalMap,Function.comp_apply,Equiv.symm_apply_apply]
    exact Quot.inductionOn t fun _ => rfl

instance : (realizedFunctor A R hR).Faithful where
  map_injective {X Y F G} h := by
    apply Subtype.ext
    apply AdmissibleCategory.onTotal_injective X.base Y.base
    funext t
    have eh := congrArg (fun g : HiggsMorphisms.Hom X.model.obj Y.model.obj =>
      g.map (X.model.e t)) h
    change totalMap X.model Y.model F.val (X.model.e t) =
      totalMap X.model Y.model G.val (X.model.e t) at eh
    simp only [totalMap,Function.comp_apply,Equiv.symm_apply_apply] at eh
    exact Y.model.e.injective eh

theorem realized_simpson :
    (realizedFunctor A R hR).Faithful ∧
    ∀ {X Y : Endpoint A R hR} (F : X ⟶ Y) (t : X.base.Total),
      (HiggsMorphisms.Hom.map ((realizedFunctor A R hR).map F)) (X.model.e t) =
        Y.model.e (F.val.onTotal t) := by
  refine ⟨inferInstance,?_⟩
  intro X Y F t
  change totalMap X.model Y.model F.val (X.model.e t) = _
  simp only [totalMap,Function.comp_apply,Equiv.symm_apply_apply]

end Realized
end ComplexFiberBundle.Geometry.HarmonicMetrics.HiggsGerms
end
