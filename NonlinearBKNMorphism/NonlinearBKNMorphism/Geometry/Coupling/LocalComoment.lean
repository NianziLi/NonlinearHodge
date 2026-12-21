import NonlinearBKNMorphism.Geometry.Coupling.VerticalPrimitive
import NonlinearBKNMorphism.Geometry.Coupling.SmoothTransport

/-!
# Parameter regularity over a smooth local trivialization

Subtracting one value per fiber first gives a smooth function in the
bundle coordinates. Integrating this difference recovers the missing
constant through the zero-mean condition. The complex parametrizations
of different fibers need not be coordinated.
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

namespace RelativeCover

variable [T2Space S] [IsManifold 𝓘(ℝ,B) ∞ S]
    [IsManifold 𝓘(ℝ,B × V) ∞ X]
    [TopologicalSpace Z] [T2Space Z] [ChartedSpace V Z] [IsManifold 𝓘(ℝ,V) ∞ Z]
    [CompactSpace Y] [ConnectedSpace Y]
    {U : Set S} {e : OpenPartialHomeomorph X (S × Z)}
    (tr : SmoothTrivialization (B := B) (V := V) f U e)
    (F : ∀ s, SymplecticSlice V Y f s W)
    (hf : ContMDiff 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ f)
    (hw : Subfibrations.SmoothTwo W) (hc : Graphs.MixedClosed (B × V) B f W)
    (cov : HasRelativeCovers (B := B) F)
    {R : Set S} (ho : IsOpen R)
    (hn : ∀ t ∈ R, IsNormalizedPrimitive (F t).measure
      ((F t).contraction (FiberComoment.along f ξ t)) (g ∘ (F t).incl))
    (hξ : ∀ x, f x ∈ R → ContMDiffAt 𝓘(ℝ,B × V) (𝓘(ℝ,B × V).prod 𝓘(ℝ,B × V)) ∞
        (fun y => (⟨y, ξ y⟩ : TangentBundle 𝓘(ℝ,B × V) X)) x)

include hf hw hc cov ho hn

omit [IsManifold 𝓘(ℝ,B × V) ∞ X] in
private theorem restore_value {x : X} (hx : f x ∈ R)
    (P : S → ℝ) (hP : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun y => g y - P (f y)) (f ⁻¹' R)) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ g x := by
  let G := fun y => g y - P (f y)
  let M := fun s => ∫ y, G ((F s).incl y) ∂(F s).measure
  have hm : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,ℝ) ∞ M (f x) :=
    smooth_fiber_integral hf hw hc cov ho hx hP
  have h₀ : ∀ᶠ t in 𝓝 (f x), (F t).volume = (F (f x)).volume :=
    (IsLocallyConstant.iff_eventually_eq _).mp (volume_locally_constant_of_mixed hf hw hc cov) (f x)
  have he (t : S) (ht : t ∈ R) : M t = -((F t).volume * P t) := by
    have := (F t).finite
    have hn' : IsNormalizedPrimitive (F t).measure
        ((F t).contraction (FiberComoment.along f ξ t)) (fun y => g ((F t).incl y)) := hn t ht
    unfold M G
    simp only [(F t).projects]
    rw [integral_sub hn'.integrable (integrable_const _), hn'.zero, integral_const,
      smul_eq_mul,zero_sub]
    rfl
  let r := (F (f x)).volume
  have ha := hP.contMDiffAt ((ho.preimage hf.continuous).mem_nhds hx)
  have hb := (contMDiffAt_const (c := r⁻¹)).mul (hm.comp x (hf x))
  apply (ha.sub hb).congr_of_eventuallyEq
  filter_upwards [(hf x).continuousAt.eventually h₀,
    (hf x).continuousAt.eventually (ho.eventually_mem hx)] with y hy hy'
  change g y = g y - P (f y) - r⁻¹ * M (f y)
  rw [he _ hy',hy,mul_neg,inv_mul_cancel_left₀ (F (f x)).volume_pos.ne']
  abel

omit ho hn
include tr hξ

theorem smooth_relative_primitive {x : X} (hx : f x ∈ U) (hr : f x ∈ R)
    (ho : IsOpen R)
    (hn : ∀ t ∈ R, IsNormalizedPrimitive (F t).measure
      ((F t).contraction (FiberComoment.along f ξ t)) (g ∘ (F t).incl)) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ g x := by
  let q := chartAt B (f x)
  let D₁ := q.source ∩ (U ∩ R)
  have h₁ : IsOpen D₁ := q.open_source.inter (tr.open_base.inter ho)
  let q₁ := q.restrOpen D₁ h₁
  let D₀ := q₁.target
  have hD : D₀ ⊆ q.target := fun _ h => h.1
  have hU (b) (hb : b ∈ D₀) : q.symm b ∈ U := (q₁.map_target hb).2.2.1
  have hR (b) (hb : b ∈ D₀) : q.symm b ∈ R := (q₁.map_target hb).2.2.2
  obtain ⟨h,-,-⟩ := coordinates tr F hx
  let : ConnectedSpace Z := h.surjective.connectedSpace h.continuous
  let o : Z := Classical.choice (inferInstance : Nonempty Z)
  let P : S → ℝ := fun s => g (e.symm (s,o))
  have hi := smooth_anchor tr F q₁.open_target hD hU
    (fun b hb => hn _ (hR b hb)) hw (fun b hb y hy => hξ y (by rw [hy]; exact hR b hb)) o
  have hx' : f x ∈ D₁ := ⟨mem_chart_source _ _, hx,hr⟩
  apply restore_value F hf hw hc cov h₁ (fun t ht => hn t ht.2.2) hx' P
  intro y hy
  have hy' : f y ∈ D₁ := hy
  have hys : y ∈ e.source := by rw [tr.source_eq]; exact hy'.2.1
  have hj : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ q (f y) :=
    contMDiffOn_chart.contMDiffAt (q.open_source.mem_nhds hy'.1)
  have hd := (hj.comp y (hf y)).prodMk
    ((smooth_second tr).contMDiffAt (e.open_source.mem_nhds hys))
  have hk : (q (f y),(e y).2) ∈ D₀ ×ˢ (Set.univ : Set Z) :=
    ⟨q₁.map_source ⟨hy'.1,hy'⟩,trivial⟩
  apply ContMDiffAt.contMDiffWithinAt
  apply ((hi.contMDiffAt ((q₁.open_target.prod isOpen_univ).mem_nhds hk)).comp y hd).congr_of_eventuallyEq
  filter_upwards [e.open_source.eventually_mem hys,
    (hf y).continuousAt.eventually (q.open_source.eventually_mem hy'.1)] with a ha hb
  change g a - P (f a) = g (e.symm (q.symm (q (f a)),(e a).2)) -
    g (e.symm (q.symm (q (f a)),o))
  rw [q.left_inv hb]
  unfold P
  rw [← tr.over_base a ha,Prod.mk.eta,e.left_inv ha]

end RelativeCover
end NonlinearBKNMorphism.Coupling.Global


