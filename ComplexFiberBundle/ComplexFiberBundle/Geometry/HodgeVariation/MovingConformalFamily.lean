import ComplexFiberBundle.Geometry.HodgeVariation.MovingCoframeChange
import ComplexFiberBundle.Geometry.HodgeVariation.FrameSectionRegularity
import ComplexFiberBundle.Geometry.Energy.JointTrialDensity

noncomputable section
open Complex Filter Set
open scoped Topology ContDiff ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open BeltramiEnergy Dirichlet Dirichlet.Parametric Dirichlet.Reduction Dirichlet.Reduction.Harmonic
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
namespace ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {X ι κ : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
    {j' : CurveAtlas X κ} {m : BeltramiRep j}

/-- Restricting the moving charts does not affect the assertion in
the original coordinate. -/
theorem movingConformal.refine {δ : Type*} {l : CurveAtlas X δ} {ρ : δ → κ}
    (h : movingConformal j' m) (hr : Refines j' l ρ) : movingConformal l m := by
  intro i z hz k hk
  change DifferentiableAt ℝ (fun w => l.e k ((j.e i).symm w)) z ∧ _
  simp only [hr.eq k]
  exact h i z hz (ρ k) (hr.source k hk)

theorem moving_of_coframes (hs : admissible m 1)
    (h : ∀ x, ∃ i k, x ∈ (j.e i).source ∧ x ∈ (j'.e k).source ∧ InCoframe j' m i k x) :
    movingConformal j' m := by
  intro i z hz k hk
  let x := (j.e i).symm z
  obtain ⟨i',k',hi',hk',he⟩ := h x
  have hi : x ∈ (j.e i).source := (j.e i).map_target hz
  have hf := (he.source hi' hi).target hi hk' hk
  obtain ⟨hd,a,ha⟩ := hf
  have hx : j.e i x = z := (j.e i).right_inv hz
  rw [hx] at hd ha
  have hμ : ‖higgsFactor * m.v i z‖ < 1 := by
    have ht := hs i z hz
    rw [Complex.ofReal_one,one_mul] at ht
    exact ht.trans_lt (by norm_num)
  refine ⟨hd,hμ,?_⟩
  change fderiv ℝ (j'.e k ∘ (j.e i).symm) z _ =
    I * fderiv ℝ (j'.e k ∘ (j.e i).symm) z _
  rw [ha,ha,intertwines hμ,mul_assoc]

variable {U M α : Type*} [NormedAddCommGroup U]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {C : Charts X (Fin 2 → ℝ) α}

/-- The defining Wirtinger ratio for the Beltrami coefficient in one
pair of coordinates near each central point. -/
def BeltramiRatios (F : Family M j) (π : U → M) (l : U → CurveAtlas X κ) : Prop :=
  ∀ x, ∃ i, x ∈ (j.e i).source ∧ ∀ᶠ p in 𝓝 ((0:U),x),
    ∃ k, p.2 ∈ ((l p.1).e k).source ∧
      let D := fderiv ℝ ((l p.1).e k ∘ (j.e i).symm) (j.e i p.2)
      D 1 + I * D I = higgsFactor * (F.m (π p.1 - π 0)).v i (j.e i p.2) * (D 1 - I * D I)

theorem moving_conformal_family [CompactSpace X]
    (F : Family M j) (π : U → M) (l : U → CurveAtlas X κ)
    (hπ : ContinuousAt π 0) (hj : FramedAtlas.CurveCompatible j C)
    (hl : ∀ᶠ y in 𝓝 0, FramedAtlas.CurveCompatible (l y) C)
    (hr : BeltramiRatios F π l) :
    ∀ᶠ y in 𝓝 0, movingConformal (l y) (F.m (π y - π 0)) := by
  let S : Set (U × X) := {p | ∃ i k, p.2 ∈ (j.e i).source ∧
    p.2 ∈ ((l p.1).e k).source ∧ InCoframe (l p.1) (F.m (π p.1 - π 0)) i k p.2}
  have hS : ({0} : Set U) ×ˢ (univ : Set X) ⊆ interior S := by
    rintro ⟨y,x⟩ ⟨hy,_⟩
    change y = 0 at hy
    subst y
    obtain ⟨i,hi,h⟩ := hr x
    apply mem_interior_iff_mem_nhds.mpr
    change ∀ᶠ p in 𝓝 ((0:U),x), p ∈ S
    filter_upwards [h, continuousAt_fst.eventually hl,
      continuousAt_snd.eventually ((j.e i).open_source.eventually_mem hi)] with p hp hcp hip
    obtain ⟨k,hk,he⟩ := hp
    refine ⟨i,k,hip,hk,coframe_of_beltrami ?_ he⟩
    have hk' : (j.e i).symm (j.e i p.2) ∈ ((l p.1).e k).source := by
      rw [(j.e i).left_inv hip]
      exact hk
    exact (FramedAtlas.curve_image_smooth hcp
      (FramedAtlas.curve_preimage_smooth hj (z := id) (i := i) contDiffAt_id
        ((j.e i).map_source hip)) hk').differentiableAt (by simp)
  obtain ⟨V,W,hV,_,hv,hw,hh⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior hS
  have ht : Tendsto (fun y => π y - π 0) (𝓝 0) (𝓝 0) := by
    have h₀ : ContinuousAt (fun y => π y - π 0) 0 := hπ.sub continuousAt_const
    simpa only [sub_self] using h₀.tendsto
  filter_upwards [hV.mem_nhds (hv (mem_singleton 0)),ht.eventually (uniform_small F)] with y hy hs
  apply moving_of_coframes hs
  intro x
  exact interior_subset (s := S) (hh (show (y,x) ∈ V ×ˢ W from ⟨hy,hw (mem_univ x)⟩))

end ComplexFiberBundle.Geometry.HodgeVariation.RelativeJoint.Coordinates
end
