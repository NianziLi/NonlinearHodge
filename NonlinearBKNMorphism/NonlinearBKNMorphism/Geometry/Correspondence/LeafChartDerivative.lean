import NonlinearBKNMorphism.Geometry.Correspondence.MonodromyConnection
import NonlinearBKNMorphism.Geometry.Correspondence.PathDifferential
import NonlinearBKNMorphism.Geometry.Correspondence.BundleBianchi

/-!
# Derivatives on arbitrary branches of the path suspension

The total derivative of the quotient map is the sum of its derivatives
in the path and fiber variables. The path variable gives the flat lift,
since the endpoint and branch derivatives are identities. This yields
the formula with arbitrary base and fiber charts.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open NonlinearBKNMorphism.Coupling.Global

namespace NonlinearBKNMorphism.Graphs.Suspension.PathCover

universe u

local instance (Y : ComplexManifold.{u}) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance (Y : ComplexManifold.{u}) : IsScalarTower ℝ ℂ Y.model :=
  IsScalarTower.restrictScalars ℝ ℂ Y.model
local instance (Y : ComplexManifold.{u}) : IsManifold 𝓘(ℝ,Y.model) ∞ Y.carrier :=
  Subfibrations.realAtlasOfComplex _ _

variable {K : KahlerBase.{u}} (L : ReductiveOfKahlerType K) [Nonempty L.Y.carrier]

local notation "Y" => ComplexManifold.carrier (ReductiveOfKahlerType.Y L)
local notation "V" => ComplexManifold.model (ReductiveOfKahlerType.Y L)
local notation "B" => ComplexManifold.model (KahlerBase.S K)
local notation "S" => ComplexManifold.carrier (KahlerBase.S K)
local notation "A" => B × V
local notation "dev" => development K L

theorem point_derivative {T E : Type*} [TopologicalSpace T] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ChartedSpace E T] {p : T → PathCover K} {φ : T → Y} {z : T}
    (hp : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,B) p z)
    (hφ : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,V) φ z) (a : E) :
    let x := (atlas K).point L (p z) (φ z)
    D E A (fun t => (atlas K).point L (p t) (φ t)) z a =
      (show A from (realConnection L).lift x (D E B p z a)) +
      (show A from ((dev).vf (p z) (φ z) (D E V φ z a)).val) := by
  intro x
  have hd := ((atlas K).point_smooth L (p z,φ z)).mdifferentiableAt (by simp)
  have hm := mfderiv_comp z hd (hp.prodMk hφ)
  rw [mfderiv_prodMk hp hφ] at hm
  have hh := (atlas K).parallel L (p z) (φ z) (D E B p z a)
  rw [(endpoint_derivative ℝ (p z)).mfderiv] at hh
  refine (DFunLike.congr_fun hm a).trans ?_
  refine (mfderiv_prod_eq_add_apply hd).trans ?_
  exact congrArg (fun u : A => u +
    (show A from ((dev).vf (p z) (φ z) (D E V φ z a)).val)) hh

theorem leaf_moving_derivative (r : S) (p : PathCover K) (z : A)
    (hz₁ : z.1 ∈ (chartAt B r).target)
    (hz₂ : (chartAt B r).symm z.1 ∈ (branch p).source)
    {φ : A → Y} (hφ : MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ,V) φ z) (w : A) :
    let q := branch p ((chartAt B r).symm z.1)
    let x := (atlas K).point L q (φ z)
    D A A (fun t => (atlas K).point L (branch p ((chartAt B r).symm t.1)) (φ t)) z w =
      (show A from (realConnection L).lift x (D B B (chartAt B r).symm z.1 w.1)) +
      (show A from ((dev).vf q (φ z) (D A V φ z w)).val) := by
  have hf : MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ,B) (Prod.fst : A → B) z :=
    differentiableAt_fst.mdifferentiableAt
  have hc := (mdifferentiable_chart (I := 𝓘(ℝ,B)) r).symm.mdifferentiableAt hz₁
  have hb := branch_derivative ℝ p hz₂
  have h := point_derivative L (hb.mdifferentiableAt.comp z (hc.comp z hf)) hφ w
  have he : D A B ((atlas K).branch p ∘ (chartAt B r).symm ∘ Prod.fst) z w =
      D B B (chartAt B r).symm z.1 w.1 := by
    unfold D
    erw [mfderiv_comp z hb.mdifferentiableAt (hc.comp z hf),hb.mfderiv,
      mfderiv_comp z hc hf,mfderiv_eq_fderiv,fderiv_fst]
    rfl
  rw [he] at h
  exact h

theorem leaf_chart_derivative (r : S) (p : PathCover K) (i : Y) (z : A)
    (hz₁ : z.1 ∈ (chartAt B r).target)
    (hz₂ : (chartAt B r).symm z.1 ∈ (branch p).source)
    (hz₃ : z.2 ∈ (chartAt V i).target) (a : B) :
    let s := (chartAt B r).symm z.1
    let q := branch p s
    let v := (chartAt V i).symm z.2
    let x := (atlas K).point L q v
    D A A (fun t : A => (atlas K).point L (branch p ((chartAt B r).symm t.1))
      ((chartAt V i).symm t.2)) z (a,0) =
      (show A from (realConnection L).lift x (D B B (chartAt B r).symm z.1 a)) := by
  have hg : MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ,V) (Prod.snd : A → V) z :=
    differentiableAt_snd.mdifferentiableAt
  have hc := (mdifferentiable_chart (I := 𝓘(ℝ,V)) i).symm.mdifferentiableAt hz₃
  have h := leaf_moving_derivative L r p z hz₁ hz₂ (hc.comp z hg) (a,0)
  have hv : D A V ((chartAt V i).symm ∘ Prod.snd) z (a,0) = 0 := by
    unfold D
    rw [mfderiv_comp z hc hg,mfderiv_eq_fderiv,fderiv_snd]
    exact map_zero (D V V (chartAt V i).symm z.2)
  rw [hv] at h
  refine h.trans ?_
  change _ + D V A _ _ 0 = _
  rw [map_zero,add_zero]
  rfl

end NonlinearBKNMorphism.Graphs.Suspension.PathCover
