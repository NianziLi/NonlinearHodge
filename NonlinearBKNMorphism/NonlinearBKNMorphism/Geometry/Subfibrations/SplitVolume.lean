import NonlinearBKNMorphism.Geometry.Subfibrations.SplitMetric
import NonlinearBKNMorphism.Geometry.Subfibrations.SplitDensity
import NonlinearBKNMorphism.Geometry.Subfibrations.SliceChart
import NonlinearBKNMorphism.Geometry.Subfibrations.SplitFubini

/-!
# Metric densities for a smooth family of immersed fibers

Restrict an arbitrary projecting chart to the prescribed complex
fiber. The Gram coefficients of the split metric become a direct
sum after a determinant-one shear.
-/

noncomputable section
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
namespace NonlinearBKNMorphism.Subfibrations
open Graphs Graphs.SmoothMorphism Transgression Coupling Bochner

universe u v w z d t

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
    [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    {P : ComplexFiberBundleOver B V X S Y}
    {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]
    {T : Type t} [TopologicalSpace T] [ChartedSpace (B × W) T] [IsManifold 𝓘(ℂ,B × W) 1 T]
    {I : TotalJ P}

namespace ImmersedFamily.PureLift

open Coupling.Global MeasureTheory MetricTensor

local instance : IsManifold 𝓘(ℝ,B × W) ∞ T := Graphs.realBaseSmooth (B × W) T
local instance : IsManifold 𝓘(ℝ,B) ∞ S := Graphs.realBaseSmooth B S
local instance : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance : FiniteDimensional ℝ W := Module.Finite.trans (R := ℝ) ℂ W

variable {Ω : Subfibrations.TwoForm (B × V) X} {η : Subfibrations.TwoForm B S}
    {F : ImmersedFamily I (B × W) T} {H : F.PureLift} {l : ℝ}
    (hη : Subfibrations.Hermitian (baseComplex B S) η)
    (hG : Subfibrations.Hermitian (baseComplex (B × W) T) (H.splitForm Ω η l))

local notation "E₀" => B × W
local notation "π₀" => P.f ∘ F.u
local notation "θ₀" => pullTwo (B × W) F.u Ω
local notation "G₀" => baseMetric (H.splitForm Ω η l) hG
local notation "A₀" => baseMetric η hη
local notation "n₀" => Module.finrank ℂ B
local notation "k₀" => Module.finrank ℂ W

section OneFiber

variable {s : S} {U : Type d} [TopologicalSpace U] [ChartedSpace W U]
    [IsManifold 𝓘(ℂ,W) 1 U]
    (Z : FiberSlice W U (P.f ∘ F.u) s (pullTwo (B × W) F.u Ω))
    (hol : ∀ y v, D W (B × W) Z.incl y (Complex.I • v) =
      Complex.I • D W (B × W) Z.incl y v)

local instance : IsManifold 𝓘(ℝ,W) ∞ U := Graphs.realBaseSmooth W U
local notation "D₀" => baseMetric Z.omega Z.positive

include hol in
theorem split_gram (y : U) (a b : B) (v w : W) :
    (G₀).form (Z.incl y) (H.lift (Z.incl y) a + D W E₀ Z.incl y v)
      (H.lift (Z.incl y) b + D W E₀ Z.incl y w) =
    l * (A₀).form s a b + (D₀).form y v w := by
  let x := Z.incl y
  let L := D W E₀ Z.incl y
  have hv (z : W) : F.π x (L z) = 0 :=
    (F.projection x (L z)).trans (Z.vertical (P.smooth.comp F.smooth) y z)
  have e (r : B) (z : W) : F.π x (H.lift x r + L z) = r := by
    rw [map_add,hv,H.right,add_zero]
  have d (r : B) (z : W) : H.projection x (H.lift x r + L z) = L z := by
    rw [map_add,H.project_horizontal,H.project_vertical x _ (hv z),zero_add]
  change val (H.splitForm Ω η l) x ![H.lift x a + L v,Complex.I • (H.lift x b + L w)] =
    l * val η s ![a,Complex.I • b] + val (pullTwo W Z.incl θ₀) y ![v,Complex.I • w]
  rw [H.split_apply,H.project_I,d,d,map_smul,e,e,val_pull Z.incl,hol,
    show P.f (F.u x) = s from Z.projects y,add_comm]

variable {c : OpenPartialHomeomorph T (B × W)} {q : OpenPartialHomeomorph S B}
    (C : Z.SliceChart c q)
    (cf : ContMDiffOn 𝓘(ℝ,B × W) 𝓘(ℝ,B × W) ∞ c c.source)
    (cb : ContMDiffOn 𝓘(ℝ,B × W) 𝓘(ℝ,B × W) ∞ c.symm c.target)
    (qf : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ q q.source)
    (qb : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ q.symm q.target)

include hol cf cb qf qb in
theorem density_eq (hl : 0 < l) (hs : s ∈ q.source) (y : U) (hy : y ∈ C.r.source)
    (forward : ∀ v, (D E₀ E₀ c (Z.incl y) v).1 = D B B q s (D E₀ B π₀ (Z.incl y) v))
    (b : Module.Basis (Fin (2*n₀)) ℝ B) (e : Module.Basis (Fin (2*k₀)) ℝ W) :
    (G₀).chartDensity (b.prod e) (n₀ + k₀) c (Z.incl y) =
    ((n₀+k₀).choose k₀ : ℝ) * l ^ n₀ * (A₀).chartDensity b n₀ q s *
      (D₀).chartDensity e k₀ C.r y := by
  have hx : Z.incl y ∈ c.source := by rwa [C.source] at hy
  have h (a : B) : D E₀ B π₀ (Z.incl y) (H.lift (Z.incl y) a) = a :=
    (F.projection _ _).symm.trans (H.right _ a)
  obtain ⟨L,hL⟩ := SplitDensity.decomposition c q C.r (Z.incl y) y hx cf cb
    ((H.lift (Z.incl y)).restrictScalars ℝ) h forward
    (forward_chartInverse q qf qb s hs) (C.velocity cf y hy)
  apply SplitDensity.chartDensity b e _ _ _ c q C.r _ _ _ hl L
  intro u v
  change (G₀).form (Z.incl y) (chartInverse c (Z.incl y) u) (chartInverse c (Z.incl y) v) = _
  rw [hL,hL]
  exact split_gram hη hG Z hol y _ _ _ _

end OneFiber

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace T] [BorelSpace T] [T2Space T] [CompactSpace T] [SecondCountableTopology T]
    [MeasurableSpace S] [BorelSpace S]
    {U : S → Type d} [∀ s, TopologicalSpace (U s)] [∀ s, ChartedSpace W (U s)]
    [∀ s, IsManifold 𝓘(ℂ,W) 1 (U s)] [∀ s, CompactSpace (U s)]
    [∀ s, SecondCountableTopology (U s)]
    [∀ s, MeasurableSpace (U s)] [∀ s, BorelSpace (U s)]
    (Z : ∀ s, FiberSlice W (U s) (P.f ∘ F.u) s (pullTwo (B × W) F.u Ω))
    (hol : ∀ s y v, D W (B × W) (Z s).incl y (Complex.I • v) =
      Complex.I • D W (B × W) (Z s).incl y v)

local instance (s : S) : IsManifold 𝓘(ℝ,W) ∞ (U s) := Graphs.realBaseSmooth W (U s)
local notation "N₀" => (Nat.choose (n₀+k₀) k₀ : ℝ) * l ^ n₀

private def fiberMeasure (s : S) : Measure (U s) :=
  (baseMetric (Z s).omega (Z s).positive).volume (realReference W) k₀

include hol in
private theorem metric_cover (hl : 0 < l) (x : T) :
    ∃ (c : OpenPartialHomeomorph T E₀) (q : OpenPartialHomeomorph S B),
      x ∈ c.source ∧ Nonempty (SplitFubini.Patch
        ((G₀).volume ((realReference B).prod (realReference W)) (n₀+k₀))
        ((A₀).volume (realReference B) n₀) (fiberMeasure Z)
        (realReference B).addHaar (realReference W).addHaar (fun s => (Z s).incl) N₀ c q) := by
  let _ : CompactSpace S := isCompact_univ_iff.mp
    ((Set.range_eq_univ.mpr F.surj) ▸ isCompact_range (P.smooth.comp F.smooth).continuous)
  let b := realReference B
  let e := realReference W
  let A := (A₀).atlas b n₀
  let C := F.projecting (A := A) (fun _ => contMDiffOn_chart)
  let c := C.c x
  let q := (A.patch (C.idx x)).chart
  have qf : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ q q.source := contMDiffOn_chart
  have qb : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ q.symm q.target := contMDiffOn_chart_symm
  let m := (G₀).chartInverseDensity (b.prod e) (n₀+k₀) c (C.forward x) (C.inverse x)
  let m' : DensityChart.InverseDensity ((G₀).volume (b.prod e) (n₀+k₀))
      (b.addHaar.prod e.addHaar) c :=
    ⟨m.J,m.positive,m.regular,by rw [← Module.Basis.prod_addHaar]; exact m.pushforward⟩
  refine ⟨c,q,C.mem x,⟨m',(A₀).chartInverseDensity b n₀ q qf qb,?_,?_,?_⟩⟩
  · intro z hz
    rw [show (c z).1 = _ from C.projects x z hz]
    exact q.map_source (C.maps x z hz)
  · intro s hs y hy
    exact hs ((Z s).projects y ▸ C.maps x ((Z s).incl y) hy)
  intro s hs
  obtain ⟨t,ht⟩ := F.surj s
  let _ : Nonempty (U s) := ⟨(Z s).e.symm ⟨t,ht⟩⟩
  obtain ⟨R⟩ := (Z s).exists_local_slice c q hs (C.forward x) (C.inverse x)
    (C.maps x) (C.projects x)
  let a := baseMetric (Z s).omega (Z s).positive
  refine ⟨R.r,a.chartInverseDensity e k₀ R.r R.forward R.inverse,R.source,R.target,?_⟩
  intro y hy
  refine ⟨R.reads y hy,?_⟩
  have hx : (Z s).incl y ∈ c.source := by rwa [R.source] at hy
  have h (v : E₀) : (D E₀ E₀ c ((Z s).incl y) v).1 =
      D B B q s (D E₀ B π₀ ((Z s).incl y) v) := by
    have hm := C.projection F.projection_diff x _ hx v
    rw [(Z s).projects y] at hm
    exact hm
  have eq := density_eq hη hG (Z s) (hol s) R (C.forward x) (C.inverse x) qf qb hl hs y hy h b e
  have hn : 0 < N₀ := mul_pos (by exact_mod_cast Nat.choose_pos (Nat.le_add_left _ _))
    (pow_pos hl _)
  change N₀ * ((G₀).chartDensity (b.prod e) (n₀+k₀) c ((Z s).incl y))⁻¹ =
    ((A₀).chartDensity b n₀ q s)⁻¹ * (a.chartDensity e k₀ R.r y)⁻¹
  rw [eq, mul_inv, mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]

include hol in
/-- Fubini for the unnormalized exterior powers of the split metric.
There is no assumption relating the measures of different fibers. -/
theorem integral (hl : 0 < l) (h : T → ℝ) (hc : Continuous h) :
    (∫ x, h x ∂wedgeVolume (H.splitForm Ω η l) hG) =
      N₀ * ∫ s, ∫ y, h ((Z s).incl y) ∂(Z s).measure ∂wedgeVolume η hη := by
  have he (s : S) : (Z s).measure = fiberMeasure Z s :=
    ((Z s).metric_measure).trans (MetricTensor.volume_basis _ _ _ (realReference W))
  rw [wedgeVolume_eq_metric, Module.finrank_prod (R := ℂ),
    (G₀).volume_basis _ _ ((realReference B).prod (realReference W)),
    wedgeVolume_eq_metric, (A₀).volume_basis _ _ (realReference B)]
  simp_rw [he]
  exact (SplitFubini.disintegration (metric_cover hη hG Z hol hl) h hc).2.2

end ImmersedFamily.PureLift
end NonlinearBKNMorphism.Subfibrations

