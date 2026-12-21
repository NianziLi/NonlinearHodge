import NonlinearBKNMorphism.Geometry.Graphs.ChartRegularity
import NonlinearBKNMorphism.Geometry.Correspondence.AdaptedCoordinates
import NonlinearBKNMorphism.Geometry.Linearization.LiftBracket

/-!
# Relative product charts from adapted coordinates

The real product charts used in the Hamiltonian calculations already
induce holomorphic vertical coordinates. Restricting to the common
domain gives product charts for the quotient bracket calculus.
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

variable {B V F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {H : RealConnection B V P.f} {U : Opens (B × F)} {ι : Type j} {x : X}
  (q : AdaptedCoordinates (P := P) H x U ι)

local notation "E" => B × V
local notation "G" => B × F
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IG" => 𝓘(ℝ,B × F)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

local instance productRealBase : IsManifold IB ∞ S := realBaseSmooth B S
local instance productComplexBase : IsManifold IC ∞ S := complexBaseSmooth B S

variable (i : ι)

theorem read_snd {y : X} (hy : y ∈ (q.charts.p i).target) (a : E) :
    fiberComponentD B V (fun z => ((q.charts.p i).symm z).2) y a =
      (D E G (q.charts.p i).symm y a).2 := by
  let L := ContinuousLinearMap.snd ℝ B F
  have hd := ((q.charts.smooth_inv i).contMDiffAt
    ((q.charts.p i).open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have he := realD_comp y
    (mdifferentiableAt_iff_differentiableAt.mpr L.differentiableAt) hd
  rw [realD_model,L.hasFDerivAt.fderiv] at he
  exact DFunLike.congr_fun he a

theorem verticalCR (t : G) (ht : t ∈ U) :
    VerticalCR P (fun z => ((q.charts.p i).symm z).2) (q.charts.p i t) := by
  intro v
  have hv := push_projection (P := P) H (P.f x) q.charts q.region q.adapt i t ht v.val
  have hzero : D E B P.f (q.charts.p i t) v.val = 0 := v.property
  rw [hzero,map_zero] at hv
  have inj : Function.Injective (axisCoord (B := B) (P.f x)) :=
    Function.LeftInverse.injective (g := fun a => baseAxis (P.f x) a (P.f x))
      (GeometricData.center_axis (P.f x))
  let L := D E G (q.charts.p i).symm (q.charts.p i t)
  have h₁ : (L v.val).1 = 0 :=
    inj (hv.symm.trans (map_zero (D B B (chartAt B (P.f x)) (P.f x))).symm)
  have h₂ : D G E (q.charts.p i) t (0,(L v.val).2) = v.val := by
    rw [← h₁, Prod.mk.eta]
    exact q.charts.dp_dq ht i _
  have h₃ := q.hol i t ht (L v.val).2
  erw [h₂, (inducedJ P H).vertical] at h₃
  have hy := (q.charts.p i).map_source (q.charts.mem i ht)
  erw [q.read_snd i hy, q.read_snd i hy, ← h₃, q.charts.dq_dp ht i]

/-- Translate the preferred base chart to the origin and restrict the
total chart to the common domain. -/
def productChart : ProductChart P F := by
  let s := P.f x
  let b := chartAt B s
  let u := Homeomorph.subRight (b s)
  let d := b.trans u.toOpenPartialHomeomorph
  let p := q.charts.p i
  let c := (p.restrOpen U U.isOpen).symm
  have h₁ : ContMDiff IC IC 2 u :=
    (contDiff_id.sub (contDiff_const (c := b s))).contMDiff
  have h₂ : ContMDiff IC IC 2 u.symm :=
    (contDiff_id.add (contDiff_const (c := b s))).contMDiff
  have h₃ : ContMDiff IB IB ∞ u :=
    (contDiff_id.sub (contDiff_const (c := b s))).contMDiff
  have h₄ : ContMDiff IB IB ∞ u.symm :=
    (contDiff_id.add (contDiff_const (c := b s))).contMDiff
  refine ⟨d,c,
    h₁.comp_contMDiffOn (contMDiffOn_chart.mono fun _ h => h.1),
    contMDiffOn_chart_symm.comp h₂.contMDiffOn (fun _ h => h.2),
    h₃.comp_contMDiffOn (contMDiffOn_chart.mono fun _ h => h.1),
    contMDiffOn_chart_symm.comp h₄.contMDiffOn (fun _ h => h.2),
    (q.charts.smooth_inv i).mono (fun _ h => h.1),
    (q.charts.smooth i).mono (fun _ h => h.1),?_,?_⟩
  · intro y hy
    have htarget : y ∈ p.target := hy.1
    have hU : p.symm y ∈ U := hy.2
    have hc : q.charts.Covers y := ⟨i,p.symm y,hU,p.right_inv htarget⟩
    refine ⟨⟨q.region y hc,mem_univ _⟩,?_⟩
    have he : b (P.f (p (p.symm y))) = b s + axisCoord s (p.symm y).1 :=
      q.adapt i _ hU
    have ha : axisCoord s (p.symm y).1 = (p.symm y).1 :=
      DFunLike.congr_fun (mfderiv_extChartAt_self (I := IB) (x := s)) _
    change (p.symm y).1 = b (P.f y) - b s
    rw [p.right_inv htarget,ha] at he
    rw [he,add_sub_cancel_left]
  intro y hy
  have htarget : y ∈ p.target := hy.1
  have h := q.verticalCR i (p.symm y) hy.2
  change VerticalCR P (fun z => (p.symm z).2) (p (p.symm y)) at h
  rwa [p.right_inv htarget] at h

theorem product_mem {t : G} (ht : t ∈ U) : q.charts.p i t ∈ (q.productChart i).c.source :=
  (q.productChart i).c.map_target (show t ∈ (q.productChart i).c.target from
    ⟨q.charts.mem i ht,ht⟩)

theorem product_read {t : G} (ht : t ∈ U) :
    (q.productChart i).c (q.charts.p i t) = t :=
  (q.charts.p i).left_inv (q.charts.mem i ht)


/-- In these coordinates a scalar bracket test on the original bundle
gives a complex derivative in the fiber variable. -/
theorem relative_of_read {t : G} (ht : t ∈ U)
    {L : (y : X) → ComplexTangent B V y} {g : G → F}
    (dg : DifferentiableAt ℝ g t)
    (hg : ∀ y ∈ (q.charts.p i).target,
      readCoord (fiberComponentD B V (fun z => ((q.charts.p i).symm z).2) y) (L y) =
        g ((q.charts.p i).symm y))
    (hb : ∀ Z : (y : X) → P.T01 y, SmoothComplexAt B V (fun y => (Z y).val) (q.charts.p i t) →
      BracketIn B V (fun y => (Z y).val) L (q.charts.p i t) (P.T01 (q.charts.p i t))) :
    DifferentiableAt ℂ (fun z => g (t.1,z)) t.2 := by
  have d : DifferentiableAt ℝ g ((q.productChart i).c (q.charts.p i t)) := by
    rwa [q.product_read i ht]
  have hg' := ((q.charts.p i).open_target.eventually_mem
    ((q.charts.p i).map_source (q.charts.mem i ht))).mono hg
  have h := (q.productChart i).relative_of_bracket (q.product_mem i ht) d hg' hb
  rw [q.product_read i ht] at h
  exact h.fiber

/-- Reading the vertical component of a pushed field agrees with taking
the ordinary vertical-coordinate derivative of the field. -/
theorem read_push (A : B →ₗ[ℝ] ((y : X) → RealT B V y)) (a : B)
    (y : X) (hy : y ∈ (q.charts.p i).target) :
    fiberComponentD B V (fun z => ((q.charts.p i).symm z).2) y (A a y) =
      (q.charts.push A a i ((q.charts.p i).symm y)).2 := by
  erw [q.read_snd i hy]
  unfold ChartFamily.push
  rw [(q.charts.p i).right_inv hy]

end NonlinearBKNMorphism.Graphs.Hamiltonian.AdaptedCoordinates
