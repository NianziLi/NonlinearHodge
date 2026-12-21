import NonlinearBKNMorphism.Geometry.HarmonicMetric.PolarizedSections

/-!
# Patching potentials along paths of solutions

A partition of unity acting linearly on the potentials need not preserve
a nonlinear equation. Instead a cutoff on the base chooses one member
of a path on each fiber. We first work near two closed sets, then use
compactness to perform finitely many such steps.
-/

noncomputable section
open Filter TopologicalSpace Set
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open ComplexFiberBundle.Geometry.ComplexBundles
open NonlinearBKNMorphism.Sections
open NonlinearHodge.PaperGeometry

namespace NonlinearBKNMorphism.HarmonicMetric.VerticalDet.FiberClass

variable {B E X S Y : Type}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × E) X] [IsManifold 𝓘(ℝ, B × E) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  (P : ComplexFiberBundleOver B E X S Y) (Q : S → (X → ℝ) → Prop)

local notation "IB" => 𝓘(ℝ,B)
local notation "IR" => 𝓘(ℝ,B × E)
local instance pathDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance pathBase : IsManifold IB ∞ S := Graphs.realBaseSmooth B S

/-- On the intersection of two solution charts we can interpolate the
potentials through solutions, smoothly in time and the point of the total
space. No compatibility conditions are imposed outside this overlap. -/
def SmoothPaths : Prop :=
  ∀ (U V : Set S) (u v : X → ℝ), IsOpen U → IsOpen V →
    (∀ x, P.f x ∈ U → ContMDiffAt IR 𝓘(ℝ,ℝ) ∞ u x) → (∀ s ∈ U, Q s u) →
    (∀ x, P.f x ∈ V → ContMDiffAt IR 𝓘(ℝ,ℝ) ∞ v x) → (∀ s ∈ V, Q s v) →
    ∃ a : ℝ × X → ℝ,
      (∀ x, P.f x ∈ U ∩ V → a (0,x) = u x) ∧
      (∀ x, P.f x ∈ U ∩ V → a (1,x) = v x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, P.f x ∈ U ∩ V →
        ContMDiffAt ((𝓘(ℝ,ℝ)).prod IR) 𝓘(ℝ,ℝ) ∞ a (t,x)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ U ∩ V, Q s (fun x => a (t,x))

private def SolvesNear (K : Set S) : Prop :=
  ∃ (U : Set S) (u : X → ℝ), IsOpen U ∧ K ⊆ U ∧
    (∀ x, P.f x ∈ U → ContMDiffAt IR 𝓘(ℝ,ℝ) ∞ u x) ∧ ∀ s ∈ U, Q s u

variable [CompactSpace S]
  (fiber : ∀ s u v, (∀ x, P.f x = s → u x = v x) → Q s u → Q s v)
  (paths : SmoothPaths P Q)

include fiber paths in
private theorem solvesNear_union {K L : Set S} (hK : IsClosed K) (hL : IsClosed L)
    (hk : SolvesNear P Q K) (hl : SolvesNear P Q L) : SolvesNear P Q (K ∪ L) := by
  classical
  obtain ⟨U,u,oU,kU,su,qu⟩ := hk
  obtain ⟨V,v,oV,lV,sv,qv⟩ := hl
  obtain ⟨a,a₀,a₁,sa,qa⟩ := paths U V u v oU oV su qu sv qv
  have hd : Disjoint (K \ V) (L \ U) :=
    disjoint_left.mpr fun _ hx hy => hx.2 (lV hy.1)
  obtain ⟨χ,h₀,h₁,hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed IB
    (hK.sdiff oV) (hL.sdiff oU) hd (n := ⊤)
  let W := U ∩ V
  let W₀ := U ∩ interior {s | χ s = 0}
  let W₁ := V ∩ interior {s | χ s = 1}
  let w := fun x => if P.f x ∈ W then a (χ (P.f x),x) else if P.f x ∈ U then u x else v x
  have oW : IsOpen W := oU.inter oV
  have o₀ : IsOpen W₀ := oU.inter isOpen_interior
  have o₁ : IsOpen W₁ := oV.inter isOpen_interior
  have e (x : X) (hx : P.f x ∈ W) : w x = a (χ (P.f x),x) := ite_eq_left hx
  have e₀ (x : X) (hx : P.f x ∈ W₀) : w x = u x := by
    by_cases h : P.f x ∈ W
    · rw [e x h, show χ (P.f x) = 0 from interior_subset hx.2, a₀ x h]
    · exact (ite_eq_right h).trans (ite_eq_left hx.1)
  have e₁ (x : X) (hx : P.f x ∈ W₁) : w x = v x := by
    by_cases h : P.f x ∈ W
    · rw [e x h, show χ (P.f x) = 1 from interior_subset hx.2, a₁ x h]
    · exact (ite_eq_right h).trans (ite_eq_right (fun hy => h ⟨hy,hx.1⟩))
  refine ⟨W ∪ W₀ ∪ W₁,w,(oW.union o₀).union o₁,?_,?_,?_⟩
  · rintro s (hs | hs)
    · by_cases hv : s ∈ V
      · exact Or.inl (Or.inl ⟨kU hs,hv⟩)
      · exact Or.inl (Or.inr ⟨kU hs,mem_interior_iff_mem_nhds.mpr
          (h₀.filter_mono (nhds_le_nhdsSet (show s ∈ K \ V from ⟨hs,hv⟩)))⟩)
    · by_cases hu : s ∈ U
      · exact Or.inl (Or.inl ⟨hu,lV hs⟩)
      · exact Or.inr ⟨lV hs,mem_interior_iff_mem_nhds.mpr
          (h₁.filter_mono (nhds_le_nhdsSet (show s ∈ L \ U from ⟨hs,hu⟩)))⟩
  · rintro x ((hx | hx) | hx)
    · have ha := (sa _ (hχ (P.f x)) x hx).comp (f := fun y => (χ (P.f y), y)) x
        (((χ.contMDiff _).comp x (P.smooth x)).prodMk contMDiffAt_id)
      apply ha.congr_of_eventuallyEq
      filter_upwards [(P.smooth x).continuousAt (oW.mem_nhds hx)] with y hy
      exact e y hy
    · apply (su x hx.1).congr_of_eventuallyEq
      filter_upwards [(P.smooth x).continuousAt (o₀.mem_nhds hx)] with y hy
      exact e₀ y hy
    · apply (sv x hx.1).congr_of_eventuallyEq
      filter_upwards [(P.smooth x).continuousAt (o₁.mem_nhds hx)] with y hy
      exact e₁ y hy
  · rintro s ((hs | hs) | hs)
    · refine fiber s _ _ ?_ (qa _ (hχ s) s hs)
      intro x hx
      rw [e x (hx.symm ▸ hs),hx]
    · exact fiber s u w (fun x hx => (e₀ x (hx.symm ▸ hs)).symm) (qu s hs.1)
    · exact fiber s v w (fun x hx => (e₁ x (hx.symm ▸ hs)).symm) (qv s hs.1)

/-- Local smooth potentials for a fiberwise equation give a global smooth
potential when the local solutions admit smooth paths on overlaps. -/
theorem glue_potentials
    (fiber : ∀ s u v, (∀ x, P.f x = s → u x = v x) → Q s u → Q s v)
    (loc : ∀ s, ∃ (U : Set S) (u : X → ℝ), IsOpen U ∧ s ∈ U ∧
      (∀ x, P.f x ∈ U → ContMDiffAt IR 𝓘(ℝ,ℝ) ∞ u x) ∧ ∀ t ∈ U, Q t u)
    (paths : SmoothPaths P Q) :
    ∃ u : X → ℝ, ContMDiff IR 𝓘(ℝ,ℝ) ∞ u ∧ ∀ s, Q s u := by
  classical
  have near (s : S) : ∃ K ∈ 𝓝 s, IsClosed K ∧ SolvesNear P Q K := by
    obtain ⟨U,u,ho,hs,hu,hq⟩ := loc s
    obtain ⟨K,hK,hc,hi⟩ := exists_mem_nhds_isClosed_subset (ho.mem_nhds hs)
    exact ⟨K,hK,hc,U,u,ho,hi,hu,hq⟩
  choose K hk hcl hsol using near
  have cover : (univ : Set S) ⊆ ⋃ s, interior (K s) :=
    fun s _ => mem_iUnion.mpr ⟨s,mem_interior_iff_mem_nhds.mpr (hk s)⟩
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover _ (fun _ => isOpen_interior) cover
  have finite (J : Finset S) : SolvesNear P Q (⋃ i ∈ J, K i) := by
    induction J using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
      exact ⟨∅,fun _ => 0,isOpen_empty,Subset.rfl,fun _ h => h.elim,fun _ h => h.elim⟩
    | @insert s J _ ih =>
      rw [Finset.set_biUnion_insert]
      exact solvesNear_union P Q fiber paths (hcl s)
        (isClosed_biUnion_finset fun i _ => hcl i) (hsol s) ih
  obtain ⟨U,u,_,hu,hs,hq⟩ := finite I
  have mem (s : S) : s ∈ U := by
    obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp (hI (mem_univ s))
    exact hu (mem_iUnion₂.mpr ⟨i,hi,interior_subset hi'⟩)
  exact ⟨u,fun x => hs x (mem _),fun s => hq s (mem s)⟩

end NonlinearBKNMorphism.HarmonicMetric.VerticalDet.FiberClass
