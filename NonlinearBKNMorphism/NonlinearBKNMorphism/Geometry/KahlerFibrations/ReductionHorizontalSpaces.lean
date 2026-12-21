import NonlinearBKNMorphism.Geometry.KahlerFibrations.ContinuousActionSplit
import NonlinearBKNMorphism.Geometry.KahlerFibrations.ReductionConnection
import NonlinearBKNMorphism.Geometry.KahlerFibrations.PolarizedActionRestriction
import NonlinearBKNMorphism.Geometry.KahlerFibrations.PolarizedChernPullback
import NonlinearBKNMorphism.Geometry.KahlerFibrations.CscKLocalTransport

/-!
Example 4.28, construction on a principal bundle with stabilizer
reduction. The polarized automorphism Lie group is presented by its
holomorphic action with the specified image. Its stabilizer is given
with its second-countable Lie group structure. The real-form splitting is
derived here from cscK transport, not included in the reduction.
The construction does not require a choice of associated bundle or of
a coupling form. Those are separate steps in the example.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Algebra.LieGroups.RealCenter

namespace ComplexFiberBundle.Geometry.KahlerFibrations

open Matsushima

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
  {ι : Type*} {L : LineAtlas n Y ι} {om : Forms n Y}
  {G : ComplexManifold.{0}} [Group G.carrier] [LieGroup 𝓘(ℂ,G.model) ∞ G.carrier]

local notation "I₀" => Icc (0:ℝ) 1

/-- Every velocity is realized by an orbit path. Its pullbacks
are a smooth family of cscK metrics in the fixed polarization, hence
admit the required correcting isotopy with imaginary initial field. -/
theorem Matsushima.PolarizedAction.orbit_transport
    (A : PolarizedAction L (complexFrame G)) (ho : Kahler om)
    (hL : InChernClass L om)
    (hc : ∃ s : ℝ, ∀ c : Patch n Y, ∀ x ∈ c.dom, CscK.scalar (om c) x = s)
    (v : G.model) :
    ∃ g : ℝ → Bihol n Y, Orbit L g (A.rho v) ∧
      ContinuousOn (fun p : ℝ × Y => (g p.1).e p.2) (I₀ ×ˢ univ) ∧ ContinuousTransport L om g := by
  let _ : IsTopologicalGroup G.carrier := topologicalGroup_of_lieGroup 𝓘(ℂ,G.model) ∞
  obtain ⟨γ,hγ,hg⟩ := (complexFrame G).lineExists v
  let g := fun t => A.act (γ t)
  let η := fun (_ : ℝ) (t : ℝ) => pull (g t) om
  refine ⟨g,A.orbit hγ,?_,?_⟩
  · have hγc : Continuous γ := by
      apply continuous_iff_continuousAt.mpr
      intro t
      have hs : Tendsto (fun s => s-t) (𝓝 t) (𝓝 0) := by
        simpa using (continuous_id.sub continuous_const).tendsto t (f := fun s : ℝ => s-t)
      have hh : Tendsto (fun s => γ (s-t) * γ t) (𝓝 t) (𝓝 (γ t)) := by
        simpa using (hγ.tend.comp hs).mul_const (γ t)
      exact hh.congr' (Eventually.of_forall fun s => by rw [← hγ.add,sub_add_cancel])
    exact (A.cont.comp ((hγc.comp continuous_fst).prodMk continuous_snd)).continuousOn
  have hk (b t : ℝ) : Kahler (η b t) := by
    refine ⟨fun c => ho.1 (move (g t) c),?_⟩
    intro c d z f hz hf hd he a b
    exact ho.2 (move (g t) c) (move (g t) d) z f hz hf hd
      (he.mono fun _ h => congrArg (fun y => (g t).e y) h) a b
  obtain ⟨s,hs⟩ := hc
  obtain ⟨V,a,ha⟩ := CscK.local_transport (η := η) (H := L)
    (U := Set.univ) (D := Set.univ) isOpen_univ isOpen_univ (subset_univ _)
    (A.smooth_path ho hγ hg) (fun b t _ => hk b t)
    (fun _ _ t _ => inChernClass_pull hL (A.lift (γ t)))
    (fun _ _ t _ => ⟨s,fun c x hx => hs (move (g t) c) x hx⟩)
  have h0 : (0:ℝ) ∈ I₀ := ⟨le_rfl,zero_le_one⟩
  have ht := ha.eqns 0 (mem_univ _)
  obtain ⟨W,hW,hw⟩ := ht.imag 0 h0
  refine ⟨a 0,W,ha.flow.zero 0 (mem_univ _),
    fun y => ha.flow.curve (mem_univ _) y,
    fun t h => ⟨ht.pullback t h,ht.lift t h⟩,hW,?_⟩
  intro c x hx
  have h := ha.flow.velocity 0 (mem_univ _) 0 h0 c (c.param x) (by
    rw [ha.flow.zero 0 (mem_univ _)]
    exact ⟨x,hx,rfl⟩)
  rw [ha.flow.zero 0 (mem_univ _),read_param_c c hx,hw c x hx] at h
  exact h

namespace Reduction

variable {S P : ComplexManifold.{0}}
  {J K D R : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J] [LieGroup 𝓘(ℝ,K) ∞ J]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace R] [ChartedSpace D R]
  [IsManifold 𝓘(ℝ,D) ∞ R] [FiniteDimensional ℝ D] [FiniteDimensional ℝ K] [SecondCountableTopology J]
  {π : PrincipalAtlas ℂ S.model G.model P.model S.carrier G.carrier P.carrier}

omit [IsManifold 𝓘(ℝ,D) ∞ R] [FiniteDimensional ℝ D] in
/-- The real form follows from the polarized action and the cscK
transport. The stabilizer needs only a second-countable Lie group
presentation. Its compactness is not required. -/
theorem stabilizerSplit
    (A : PolarizedAction L (complexFrame G)) (ho : Kahler om)
    (hL : InChernClass L om)
    (hc : ∃ s : ℝ, ∀ c : Patch n Y, ∀ x ∈ c.dom, CscK.scalar (om c) x = s)
    (i : WeakReduction π J K D R) (hi : Function.Injective i.hom)
    (he : ∀ g, pull (A.act g) om = om ↔ ∃ k, i.hom k = g) :
    i.split := by
  let _ : IsTopologicalGroup J := topologicalGroup_of_lieGroup 𝓘(ℝ,K) ∞
  let B := A.compactAction i.hom i.homSmooth hi he
  exact action_split_continuous (G := G) ho hL i.hom A.rho A.injective B
    (B.continuous_from_slice (CompactAction.real_pt_continuous (K := K) (J := J)) B.transversal)
    (A.orbit_transport ho hL hc)

/-- The stabilizer reduction of any holomorphic principal bundle
in Example 4.28 gives a complex unitary connection and its restricted
real connection. The differential on the tangent intersection is a
complex isomorphism. The kernels at every point are its right translates. -/
theorem reductionHorizontalSpaces
    (A : PolarizedAction L (complexFrame G)) (ho : Kahler om)
    (hL : InChernClass L om)
    (hc : ∃ s : ℝ, ∀ c : Patch n Y, ∀ x ∈ c.dom, CscK.scalar (om c) x = s)
    (i : WeakReduction π J K D R) (hi : Function.Injective i.hom)
    (he : ∀ g, pull (A.act g) om = om ↔ ∃ k, i.hom k = g) :
    i.HasHorizontalConnection := by
  exact i.horizontalConnection (stabilizerSplit A ho hL hc i hi he)

end Reduction
end ComplexFiberBundle.Geometry.KahlerFibrations
end
