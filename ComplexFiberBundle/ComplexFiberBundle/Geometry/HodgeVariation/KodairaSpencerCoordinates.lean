import ComplexFiberBundle.Geometry.HodgeVariation.NoInfinitesimalAutomorphisms
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContinuousMap unitInterval
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedOrbit
open MarkedSeparation
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

variable {S : Type v} [TopologicalSpace S]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {A : Opens V}
  {C : A → Curve.{u,v} S} {a : A}

/-- Relative coordinate presentations at a fixed central curve. We
index by its distinguished charts. The last field records the base
and fiber parts of the derivative of a joint chart transition. -/
structure Presentation (C : A → Curve.{u,v} S) (a : A) where
  e : (C a).X → ∀ b, OpenPartialHomeomorph (C b).X ℂ
  center : ∀ i, e i a = chartAt ℂ i
  source : ∀ i x : (C a).X, x ∈ (chartAt ℂ i).source →
    ∀ᶠ z : A × S in 𝓝 (a,(C a).mark.symm x),
      Adapted (e i z.1) ((C z.1).mark z.2) ∧ ContinuousAt (coordinate C (e i)) z
  target : ∀ i x : (C a).X, x ∈ (chartAt ℂ i).source →
    ∀ᶠ z : A × ℂ in 𝓝 (a,chartAt ℂ i x), z.2 ∈ (e i z.1).target ∧
      ContinuousAt (MarkedSeparation.lift C (e i)) z
  basePart : (C a).X → (C a).X → (C a).X → V →L[ℂ] ℂ
  transition : ∀ i j x : (C a).X, x ∈ (chartAt ℂ i).source → x ∈ (chartAt ℂ j).source →
    ∃ G : V × ℂ → ℂ, ∃ L : V × ℂ →L[ℂ] ℂ,
      HasStrictFDerivAt G L (a.val,chartAt ℂ i x) ∧
      (∀ u z, L (u,z) = basePart i j x u +
        deriv (chartAt ℂ j ∘ (chartAt ℂ i).symm) (chartAt ℂ i x) * z) ∧
      ∀ᶠ z : A × S in 𝓝 (a,(C a).mark.symm x),
        G (z.1.val,coordinate C (e i) z) = coordinate C (e j) z

namespace Presentation
variable (P : Presentation C a)

def Linearized (u : V) (v : (C a).X → (C a).X → ℂ) : Prop :=
  (∀ i x, x ∈ (chartAt ℂ i).source →
    AnalyticAt ℂ (v i ∘ (chartAt ℂ i).symm) (chartAt ℂ i x)) ∧
  ∀ i j x : (C a).X, x ∈ (chartAt ℂ i).source → x ∈ (chartAt ℂ j).source →
    P.basePart i j x u + deriv ((chartAt ℂ j) ∘ (chartAt ℂ i).symm) (chartAt ℂ i x) *
      v i x = v j x

/-- Čech injectivity of Kodaira--Spencer. A base derivative which is
a coboundary of local holomorphic fields has zero direction. -/
def InjectiveKS : Prop := ∀ u v, P.Linearized u v → u = 0

theorem linearized_zero [CompactSpace S] [T2Space S] {g : ℕ}
    (hg : HasGenus S g) (h2 : 2 ≤ g) (hi : P.InjectiveKS)
    {u : V} {v : (C a).X → (C a).X → ℂ} (h : P.Linearized u v) :
    u = 0 ∧ ∀ i x, x ∈ (chartAt ℂ i).source → v i x = 0 := by
  have hu := hi u v h
  subst u
  have hv : HolomorphicField v := by
    refine ⟨h.1,fun i j x hx hy => ?_⟩
    simpa only [map_zero,zero_add] using h.2 i j x hx hy
  let _ := (C a).mark.compactSpace
  let _ := (C a).mark.t2Space
  have hd := periodsThroughMarking (C a).mark hg
  let _ : ConnectedSpace (C a).X := hd.1
  exact ⟨rfl,field_zero (geometricGenusOfSurfaceGenus (C a).atlas hd h2) hv⟩

def domain (i : (C a).X) : Set S := (C a).mark ⁻¹' (chartAt ℂ i).source

theorem at_source (i : (C a).X) (s : S) (hs : s ∈ domain (a := a) (C := C) i) :
    ∀ᶠ z : A × S in 𝓝 (a,s),
      Adapted (P.e i z.1) ((C z.1).mark z.2) ∧ ContinuousAt (coordinate C (P.e i)) z := by
  simpa only [Homeomorph.symm_apply_apply] using P.source i ((C a).mark s) hs

theorem at_center (i : (C a).X) (s : S) :
    coordinate C (P.e i) (a,s) = chartAt ℂ i ((C a).mark s) := by
  change P.e i a _ = _
  rw [P.center]

end Presentation
end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedOrbit
end
