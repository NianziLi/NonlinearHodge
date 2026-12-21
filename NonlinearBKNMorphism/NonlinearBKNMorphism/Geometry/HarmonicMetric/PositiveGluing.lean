import NonlinearBKNMorphism.Geometry.HarmonicMetric.FiberPotentialMean
import NonlinearBKNMorphism.Geometry.HarmonicMetric.PositiveOpen

/-!
# A relatively positive metric on a fiberwise positive line

On each compact fiber the real ddᶜ lemma gives a single potential.
After extension, openness gives a neighborhood in the base on which
that potential works. Patching over the base constructs one smooth
Hermitian metric with positive curvature on all fibers.
-/

noncomputable section
open Filter TopologicalSpace Set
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

namespace NonlinearBKNMorphism.HarmonicMetric

set_option maxHeartbeats 1000000

variable {B E X S Y : Type}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {P : ComplexFiberBundleOver B E X S Y}
  {D : QuotientDbar P}

local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)

open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Definition42
open Graphs Graphs.ComplexCoordinates Bochner

namespace VerticalDet

variable (C : BaseCover (dolbeaultJ P D)) (hC : C.toCover.Smooth)
  (hD : RealizesDbar P D)

local notation "IM" => 𝓘(ℂ,B × E)
local notation "IR" => 𝓘(ℝ,B × E)

open Subfibrations Coupling.Global
open Graphs.Hamiltonian MetricChart
local notation "A" => B × E
local instance gluedFamilyDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

open Polarized.Potential Slices

variable [IsManifold 𝓘(ℂ,B × E) 1 X]


namespace FiberClass

local notation "F" s => Fiber C hC hD s
local notation "j" => inc C hC hD
local notation "δ" => Coupling.Global.D
variable (L : Bochner.Line.Atlas (B × E) X)


local instance gluedReal : IsManifold IB ∞ S := realBaseSmooth B S

omit [IsManifold IM 1 X] in
theorem positive_pull {α : TwoForm A X} {s : S} (h : OnFiber P α s)
    (x : F s) (v : E) (hv : v ≠ 0) :
    0 < val (pullTwo E (j s) α) x ![v,Complex.I • v] := by
  rw [val_pull,Slices.complex C hC hD s]
  refine h _ (inc_eq C hC hD s x) _ (tangent C hC hD s x v).property ?_
  have hi : Function.Injective (δ E A (j s) x) := (coords C hC hD s).injective x
  exact fun he => hv (hi (he.trans (map_zero _).symm))

variable [CompactSpace Y]

theorem positive_metric (h : Polarized C hC hD L) :
    ∃ N : Bochner.Line.Atlas (B × E) X, N.U = L.U ∧ N.g = L.g ∧
      ExactTwo (N.c₁ - L.c₁) ∧ ∀ x, Positive P N.c₁ x := by
  let _ : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace B S
  choose u hu hp using positive_at C hC hD L h
  let M := fun s => scale L (u s) (hu s)
  let U := fun i => {s | OnFiber P (M i).c₁ s}
  obtain ⟨ρ,sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate IB isClosed_univ U
    (fun i => fiber_open C hC hD _ (M i).smooth_c₁)
    (fun s _ => Set.mem_iUnion.mpr ⟨s,hp s⟩)
  let N := scale L (patched ρ u P) (patched_smooth (P := P) ρ u hu)
  refine ⟨N,rfl,rfl,N.c₁_metric_exact L rfl rfl,?_⟩
  have positive (s : S) : OnFiber P N.c₁ s := by
    apply vertical C hC hD
    intro x v hv
    unfold N
    rw [curvature_sum C hC hD L ρ u hu]
    have hpos (i : S) (hi : i ∈ ρ.finsupport s) :
        0 < val (pullTwo E (j s) (M i).c₁) x ![v,Complex.I • v] :=
      positive_pull C hC hD (sub i ((ρ.mem_fintsupport_iff s i).mp
        (ρ.finsupport_subset_fintsupport s hi))) x v hv
    obtain ⟨i,hi⟩ := ρ.exists_pos_of_mem (mem_univ s)
    have hm := (ρ.mem_finsupport s).mpr hi.ne'
    exact Finset.sum_pos' (fun l hl => mul_nonneg (ρ.nonneg l s) (hpos l hl).le)
      ⟨i,hm,mul_pos hi (hpos i hm)⟩
  exact fun x => positive (P.f x) x rfl

theorem relative_positive (h : Polarized C hC hD L) :
    ∃ (ωX : TwoForm A X) (g : FiberwiseKahlerMetric P),
      SmoothTwo ωX ∧ ClosedTwo ωX ∧ TypeEleven (baseComplex A X) ωX ∧
      ExactTwo (ωX - L.c₁) ∧ (∀ x, Positive P ωX x) ∧
      ∀ (x : X) (a b : verticalSpace B E P.f x),
        val ωX x ![a.val,b.val] = g.omegaRel.form x a b := by
  obtain ⟨N,_,_,he,hp⟩ := positive_metric C hC hD L h
  have eq (x : X) (a : verticalSpace B E P.f x) : (P.J x a).val = Complex.I • (show B × E from a.val) :=
    (inducedJ_vertical P D x a).symm.trans (hD x a.val)
  have ht (x : X) (a b : verticalSpace B E P.f x) :
      val N.c₁ x ![(P.J x a).val,(P.J x b).val] = val N.c₁ x ![a.val,b.val] := by
    rw [eq x a,eq x b]
    exact N.type_c₁ x a.val b.val
  have hpos (x : X) (a : verticalSpace B E P.f x) (ha : a ≠ 0) :
      0 < val N.c₁ x ![a.val,(P.J x a).val] := by
    rw [eq x a]
    exact hp x _ a.property (fun h => ha (Subtype.ext h))
  exact ⟨N.c₁,RestrictedMetric.fiberMetric P N.c₁ N.smooth_c₁ N.closed_c₁ ht hpos,
    N.smooth_c₁,N.closed_c₁,N.type_c₁,he,hp,fun _ _ _ => rfl⟩

end FiberClass
end VerticalDet
end NonlinearBKNMorphism.HarmonicMetric
