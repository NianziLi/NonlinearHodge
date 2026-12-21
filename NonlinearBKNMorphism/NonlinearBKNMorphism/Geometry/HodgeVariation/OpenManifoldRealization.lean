import NonlinearBKNMorphism.Geometry.HodgeVariation.HolomorphicClassMap
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

/-- Postcomposition by the open embedding, at complex regularity one. -/
theorem open_target_iff {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace Y] [ChartedSpace V Y] (U : Opens V) (f : Y → U) (y : Y) :
    ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,V) 1 (Subtype.val ∘ f) y ↔ ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,V) 1 f y :=
  ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..

def Joinable (V M : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace V (X i)]
    (α : ∀ i, X i → M) : Prop :=
  ∀ (i j : ι) (x : X i) (y : X j), α i x = α j y →
    ∃ g : X i → X j, g x = y ∧ ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,V) 1 g x ∧
      ∀ᶠ z in 𝓝 x, α i z = α j (g z)

variable {V M ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace V (X i)]
  [∀ i, IsManifold 𝓘(ℂ,V) 1 (X i)] (α : ∀ i, X i → M)

def domain (V : Type*) [NormedAddCommGroup V] [∀ i, ChartedSpace V (X i)] (k : Σ i, X i) :
    Opens V := ⟨(chartAt V k.2).target,(chartAt V k.2).open_target⟩

def basePoint (V : Type*) [NormedAddCommGroup V] [∀ i, ChartedSpace V (X i)] (k : Σ i, X i) :
    domain V k := ⟨chartAt V k.2 k.2,(chartAt V k.2).map_source (mem_chart_source V k.2)⟩

def inverseChart (V : Type*) [NormedAddCommGroup V] [∀ i, ChartedSpace V (X i)]
    (k : Σ i, X i) (y : domain V k) : M := α k.1 ((chartAt V k.2).symm y.val)

theorem local_compatibility (h : Joinable V M α) (inj : ∀ i, Function.Injective (α i)) :
    Compatible (D := domain (X := X) V) (basePoint V) (inverseChart α V) := by
  intro i j
  let a := chartAt V i.2
  let b := chartAt V j.2
  let A := inverseChart α V i
  let B := inverseChart α V j
  let k := switch A B (basePoint V j)
  have aux (z : domain V i) (hz : z ∈ overlap A B) :
      overlap A B ∈ 𝓝 z ∧ ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,V) 1 k z := by
    obtain ⟨y,hy⟩ := hz
    obtain ⟨f,hf,hc,he⟩ := h i.1 j.1 (a.symm z.val) (b.symm y.val) hy.symm
    have h₁ : ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,V) 1 a.symm z.val :=
      (contMDiffOn_chart_symm _ z.property).contMDiffAt (a.open_target.mem_nhds z.property)
    have h₂ : ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,V) 1 (fun w : domain V i => a.symm w.val) z :=
      contMDiffAt_subtype_iff.mpr h₁
    have h₃ := hc.comp z h₂
    have hb : f (a.symm z.val) ∈ b.source := hf.symm ▸ b.map_target y.property
    have h₄ : ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,V) 1 b (f (a.symm z.val)) :=
      (contMDiffOn_chart _ hb).contMDiffAt (b.open_source.mem_nhds hb)
    have h₅ : ∀ᶠ w : domain V i in 𝓝 z,
        w ∈ overlap A B ∧ (k w).val = b (f (a.symm w.val)) := by
      filter_upwards [h₂.continuousAt.eventually he,
        h₃.continuousAt (b.open_source.mem_nhds hb)] with w hw ht
      have ht' : f (a.symm w.val) ∈ b.source := ht
      have hs : w ∈ overlap A B := by
        refine ⟨⟨_,b.map_source ht'⟩,?_⟩
        change α j.1 (b.symm (b (f (a.symm w.val)))) = _
        rw [b.left_inv ht']
        exact hw.symm
      refine ⟨hs,?_⟩
      have hm : b.symm (k w).val = f (a.symm w.val) :=
        inj j.1 ((switch_spec (basePoint V j) hs).trans hw)
      exact (b.right_inv (k w).property).symm.trans (congrArg b hm)
    refine ⟨h₅.mono (fun _ hw => hw.1),(open_target_iff _ k z).mp ?_⟩
    exact (h₄.comp z h₃).congr_of_eventuallyEq (h₅.mono fun _ hw => hw.2)
  exact ⟨isOpen_iff_mem_nhds.mpr (fun z hz => (aux z hz).1),
    fun z hz => (aux z hz).2.contMDiffWithinAt⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
end


open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas


/-- A local parametrization with holomorphic local inverses. -/
def LocalModel (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] [ChartedSpace V X] [ChartedSpace V M]
    (f : X → M) : Prop :=
  ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) 1 f ∧
    ∀ x, ∃ g : M → X, g (f x) = x ∧
      ∀ᶠ y in 𝓝 (f x), ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,V) 1 g y ∧ f (g y) = y

variable {V M ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace V (X i)]
  [∀ i, IsManifold 𝓘(ℂ,V) 1 (X i)] (α : ∀ i, X i → M)

theorem join_manifolds (h : Joinable V M α) (inj : ∀ i, Function.Injective (α i))
    (cov : ∀ m, ∃ i, m ∈ range (α i)) :
    ∃ (_t : TopologicalSpace M) (_c : ChartedSpace V M),
      IsManifold 𝓘(ℂ,V) 1 M ∧ ∀ i, LocalModel V (α i) := by
  have hi (k : Σ i, X i) : Function.Injective (inverseChart α V k) := by
    intro x y he
    exact Subtype.ext ((chartAt V k.2).symm.injOn x.property y.property (inj k.1 he))
  have hc (m : M) : ∃ k, m ∈ range (inverseChart α V k) := by
    obtain ⟨i,x,rfl⟩ := cov m
    refine ⟨⟨i,x⟩,basePoint V ⟨i,x⟩,?_⟩
    exact congrArg (α i) ((chartAt V x).left_inv (mem_chart_source V x))
  obtain ⟨t,c,hM,real⟩ := realize (basePoint V) (inverseChart α V) hi hc
    (local_compatibility α h inj)
  have chart (i : ι) (x : X i) :
      ∃ f : OpenPartialHomeomorph M V,
        f ∈ atlas V M ∧ f.target = (chartAt V x).target ∧
        ∀ y ∈ f.target, f.symm y = α i ((chartAt V x).symm y) := by
    obtain ⟨f,hf,_,ht,he⟩ := (real ⟨i,x⟩).2
    refine ⟨f,hf,ht,fun y hy => he ⟨y,?_⟩⟩
    rw [ht] at hy
    exact hy
  refine ⟨t,c,hM,fun i => ⟨?_,?_⟩⟩
  · intro x
    obtain ⟨f,hf,ht,he⟩ := chart i x
    let a := chartAt V x
    have hx := mem_chart_source V x
    have hy : a x ∈ f.target := ht.symm ▸ a.map_source hx
    have ha : ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,V) 1 a x :=
      (contMDiffOn_chart _ hx).contMDiffAt (a.open_source.mem_nhds hx)
    have hs : ContMDiffOn 𝓘(ℂ,V) 𝓘(ℂ,V) 1 f.symm f.target :=
      contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hf)
    apply (((hs _ hy).contMDiffAt (f.open_target.mem_nhds hy)).comp x ha).congr_of_eventuallyEq
    filter_upwards [a.open_source.mem_nhds hx] with z hz
    have h₁ := he (a z) (ht.symm ▸ a.map_source hz)
    exact (congrArg (α i) (a.left_inv hz)).symm.trans h₁.symm
  · intro x
    obtain ⟨f,hf,ht,he⟩ := chart i x
    let a := chartAt V x
    have hx := mem_chart_source V x
    have hy : a x ∈ f.target := ht.symm ▸ a.map_source hx
    have h₁ : f.symm (a x) = α i x := (he _ hy).trans (congrArg (α i) (a.left_inv hx))
    have hs : α i x ∈ f.source := h₁ ▸ f.map_target hy
    refine ⟨a.symm ∘ f,?_,?_⟩
    · rw [← h₁,Function.comp_apply,f.right_inv hy,a.left_inv hx]
    filter_upwards [f.open_source.mem_nhds hs] with z hz
    have hu : f z ∈ a.target := ht ▸ f.map_source hz
    have hh : ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,V) 1 a.symm (f z) :=
      (contMDiffOn_chart_symm _ hu).contMDiffAt (a.open_target.mem_nhds hu)
    exact ⟨hh.comp z (contMDiffAt_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas hf) hz),(he _ (f.map_source hz)).symm.trans (f.left_inv hz)⟩

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
end
