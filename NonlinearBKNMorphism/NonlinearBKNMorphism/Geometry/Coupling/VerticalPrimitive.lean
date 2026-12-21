import NonlinearBKNMorphism.Geometry.Coupling.BundleRelative
import NonlinearBKNMorphism.Geometry.Coupling.ContractionRegularity
import NonlinearBKNMorphism.Geometry.Coupling.ParametricPrimitive

/-!
# Vertical primitives in an arbitrary real trivialization

The parametrizations defining the Kähler fiber measures are taken
independently on each fiber. The local product chart need not preserve
the complex structure.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open NzLean.DifferentialGeometry.Bundle214
open Bochner MeasureTheory Set Filter Subfibrations
open scoped Manifold ContDiff Topology

universe u v w z r

variable {B V : Type u} {X : Type v} {S : Type w} {Z : Type z} {Y : Type r}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X]
    [TopologicalSpace S] [ChartedSpace B S]
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    [FiniteDimensional ℝ V]
    {f : X → S} {W : Subfibrations.TwoForm (B × V) X}
    {g : X → ℝ} {ξ : (x : X) → TangentSpace 𝓘(ℝ,B × V) x}
    {s : S}

variable [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]

local notation "E" => B × V

namespace SymplecticSlice

variable (F : SymplecticSlice V Y f s W)

omit [TopologicalSpace S] [ChartedSpace B S] in
theorem primitive_chart
    (hn : IsNormalizedPrimitive F.measure (F.contraction (FiberComoment.along f ξ s)) (g ∘ F.incl))
    (c : OpenPartialHomeomorph Y V) (hc : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ c c.source)
    (p : V → X) (hp : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ p c.target)
    (he : F.incl ∘ c.symm = p) (z : V) (hz : z ∈ c.target) :
    DifferentiableAt ℝ (g ∘ p) z ∧
      fderiv ℝ (g ∘ p) z = -((pairMap (val W (p z)) (ξ (p z))).comp (D V E p z)) := by
  subst p
  have hi := ((F.smooth_inverse c hc hp).contMDiffAt (c.open_target.mem_nhds hz)).mdifferentiableAt
    (by simp)
  have hd := hn.differentiable (c.symm z)
  have hm : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,E) F.incl (c.symm z) :=
    (F.smooth _).mdifferentiableAt (by simp)
  refine ⟨mdifferentiableAt_iff_differentiableAt.mp (hd.comp z hi),?_⟩
  have h := mfderiv_comp z hd hi
  rw [mfderiv_eq_fderiv,hn.differential] at h
  rw [Function.comp_assoc] at h
  refine Eq.trans h ?_
  unfold D
  rw [mfderiv_comp z hm hi]
  rfl

end SymplecticSlice

namespace RelativeCover

variable [TopologicalSpace Z] [ChartedSpace V Z] [T2Space Z] [IsManifold 𝓘(ℝ,V) ∞ Z]
    [CompactSpace Y]
    {U : Set S} {e : OpenPartialHomeomorph X (S × Z)}
    (tr : SmoothTrivialization (B := B) (V := V) f U e)
    (F : ∀ s, SymplecticSlice V Y f s W)

include tr

private theorem primitive_fiber
    (hs : s ∈ U)
    (hn : IsNormalizedPrimitive (F s).measure
      ((F s).contraction (FiberComoment.along f ξ s)) (g ∘ (F s).incl))
    (a : Z) (p : V → X) (hp : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ p (chartAt V a).target)
    (he : ∀ v, p v = e.symm (s,(chartAt V a).symm v))
    (z : V) (hz : z ∈ (chartAt V a).target) :
    DifferentiableAt ℝ (g ∘ p) z ∧
      fderiv ℝ (g ∘ p) z = -((pairMap (val W (p z)) (ξ (p z))).comp (D V E p z)) := by
  obtain ⟨h,h₁,h₂⟩ := coordinates tr F hs
  let c := h.transOpenPartialHomeomorph (chartAt V a)
  have hr : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ h := by
    rw [funext h₁]
    intro y
    have hy := in_source tr F hs y
    have h₀ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ (F s).incl := (F s).smooth
    exact ((smooth_second tr).contMDiffAt (e.open_source.mem_nhds hy)).comp y (h₀ y)
  have hl : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (chartAt V a) (chartAt V a).source :=
    contMDiffOn_chart
  have hc : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ c c.source :=
    hl.comp hr.contMDiffOn (fun _ h => h)
  exact (F s).primitive_chart hn c hc p hp
    (funext fun v => (h₂ ((chartAt V a).symm v)).trans (he v).symm) z hz

variable {D₀ : Set B} (ho : IsOpen D₀)
    (hD : D₀ ⊆ (chartAt B s).target)
    (hU : ∀ b ∈ D₀, (chartAt B s).symm b ∈ U)
    (hn : ∀ b ∈ D₀, IsNormalizedPrimitive (F ((chartAt B s).symm b)).measure
      ((F ((chartAt B s).symm b)).contraction
        (FiberComoment.along f ξ ((chartAt B s).symm b)))
      (g ∘ (F ((chartAt B s).symm b)).incl))

local notation "q" => chartAt B s
local notation "G" => fun (b : B) (z : Z) => g (e.symm (OpenPartialHomeomorph.symm (chartAt B s) b,z))

include hn hU hD

private theorem relative_reg (z : Z) :
    let k := chartAt V z
    let J := fun p : B × V => e.symm ((q).symm p.1,k.symm p.2)
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ J (D₀ ×ˢ k.target) ∧
    ∀ b ∈ D₀, ∀ w ∈ k.target,
      DifferentiableAt ℝ ((G) b ∘ k.symm) w ∧
        fderiv ℝ ((G) b ∘ k.symm) w =
          -((pairMap (val W (J (b,w))) (ξ (J (b,w)))).comp (D V E (J ∘ Prod.mk b) w)) := by
  intro k J
  let d := e.trans ((q).prod k)
  have ht : D₀ ×ˢ k.target ⊆ d.target := by
    intro t h
    refine ⟨⟨hD h.1,h.2⟩,?_⟩
    rw [tr.target_eq]
    exact ⟨hU _ h.1,trivial⟩
  have hp : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ J (D₀ ×ˢ k.target) :=
    (product_chart tr s z).2.1.mono ht
  refine ⟨hp,?_⟩
  intro b hb w hw
  have h₁ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ (Prod.mk b) :=
    contMDiff_const.prodMk_space contMDiff_id
  exact primitive_fiber tr F (hU b hb) (hn b hb) z (J ∘ Prod.mk b)
    (hp.comp h₁.contMDiffOn (fun _ hz => ⟨hb,hz⟩)) (fun _ => rfl) w hw

variable [IsManifold 𝓘(ℝ,B × V) ∞ X]
    (hw : Subfibrations.SmoothTwo W)
    (hξ : ∀ b ∈ D₀, ∀ x, f x = (chartAt B s).symm b →
      ContMDiffAt 𝓘(ℝ,B × V) (𝓘(ℝ,B × V).prod 𝓘(ℝ,B × V)) ∞
        (fun y => (⟨y, ξ y⟩ : TangentBundle 𝓘(ℝ,B × V) X)) x)

include hw hξ ho

theorem smooth_anchor [PreconnectedSpace Z] (o : Z) :
    ContMDiffOn (𝓘(ℝ,B).prod 𝓘(ℝ,V)) 𝓘(ℝ,ℝ) ∞
      (fun p : B × Z => (G) p.1 p.2 - (G) p.1 o) (D₀ ×ˢ univ) := by
  refine parametric_primitive ho (G) ?_ ?_ o
  · intro b hb z
    let k := chartAt V z
    have hz : z ∈ k.source := mem_chart_source _ _
    have hd := ((relative_reg tr F hD hU hn z).2 b hb (k z) (k.map_source hz)).1
    have hk : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,V) k z :=
      (mdifferentiable_chart z).mdifferentiableAt hz
    apply (hd.mdifferentiableAt.comp z hk).congr_of_eventuallyEq
    filter_upwards [k.open_source.eventually_mem hz] with y hy
    exact congrArg ((G) b) (k.left_inv hy).symm
  intro z
  let k := chartAt V z
  let J := fun p : B × V => e.symm ((q).symm p.1,k.symm p.2)
  let L := ContinuousLinearMap.inr ℝ B V
  obtain ⟨hp,hd⟩ := relative_reg tr F hD hU hn z
  have ha (t : B × V) (ht : t ∈ D₀ ×ˢ k.target) : f (J t) = (q).symm t.1 := by
    have h : ((q).symm t.1,k.symm t.2) ∈ e.target := by
      rw [tr.target_eq]
      exact ⟨hU _ ht.1,trivial⟩
    exact (tr.over_base _ (e.map_target h)).symm.trans (congrArg Prod.fst (e.right_inv h))
  have hC := smooth_contraction_plot hw (ho.prod k.open_target) hp
    (ξ := ξ) (fun t ht => hξ t.1 ht.1 _ (ha t ht))
  apply ((hC.clm_comp (contDiffOn_const (c := L))).neg).congr
  rintro ⟨b,w⟩ ⟨hb,hw'⟩
  have ht : (b,w) ∈ D₀ ×ˢ k.target := ⟨hb,hw'⟩
  have hm : HasFDerivAt (Prod.mk b) L w :=
    (hasFDerivAt_const b w).prodMk (hasFDerivAt_id (𝕜 := ℝ) w)
  have hj := (hp.contMDiffAt ((ho.prod k.open_target).mem_nhds ht)).mdifferentiableAt (by simp)
  have eq := mfderiv_comp w (f := Prod.mk b) (g := J) hj hm.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv (f := Prod.mk b),hm.fderiv] at eq
  refine (hd b hb w hw').2.trans ?_
  change -((pairMap (val W (J (b,w))) (ξ (J (b,w)))).comp (D V E (J ∘ Prod.mk b) w)) = _
  unfold D
  rw [eq]
  rfl

end RelativeCover
end NonlinearBKNMorphism.Coupling.Global

