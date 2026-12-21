import NonlinearBKNMorphism.Geometry.Subfibrations.ActionFlow
import NonlinearBKNMorphism.Geometry.Graphs.InducedAtlas

/-!
# Stabilizer Lie algebra and tangential infinitesimal actions

The Lie algebra of the stabilizer is read from its inclusion at the
identity. For the reverse direction tangency gives an entire one-parameter
group preserving the closed submanifold. The velocity of that subgroup
is in the image of the differential of the inclusion.
-/

noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology
open NonlinearBKNMorphism.Coupling.Associated

namespace NonlinearBKNMorphism.Subfibrations

section Differential

variable {E F A X Y Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Y] [ChartedSpace F Y]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace Z] [ChartedSpace A Z]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℝ,F) ∞ Y]
    {i : Y → X} {y : Y}

local notation "J" => 𝓘(ℝ,E)
local notation "K" => 𝓘(ℝ,F)
local notation "Iₐ" => 𝓘(ℝ,A)


private theorem smooth_retraction_at (hi : ContMDiffAt K J ∞ i y)
    (hd : Function.Injective (mfderiv K J i y)) (he : Topology.IsEmbedding i) :
    ∃ r : X → Y, ContMDiffAt J K ∞ r (i y) ∧
      (r ∘ i =ᶠ[𝓝 y] id) ∧ ∀ᶠ x in 𝓝 (i y), x ∈ range i → i (r x) = x := by
  obtain ⟨r,hr,hri⟩ := Graphs.Immersed.leftInverse hi hd
  refine ⟨r,hr,hri,?_⟩
  have hh : ∀ᶠ z in comap i (𝓝 (i y)), r (i z) = z := by
    rw [← he.isInducing.nhds_eq_comap]
    exact hri
  filter_upwards [eventually_comap.mp hh] with x hx
  rintro ⟨z,rfl⟩
  exact congrArg i (hx z rfl)

/-- The tangent image criterion for an arbitrary ambient manifold. -/
theorem differential_in_embedding {f : Z → X} {z : Z} (hf : MDifferentiableAt Iₐ J f z)
    (h₀ : f z = i y) (hs : ∀ᶠ w in 𝓝 z, f w ∈ range i)
    (hi : ContMDiffAt K J ∞ i y) (hd : Function.Injective (mfderiv K J i y))
    (he : Topology.IsEmbedding i) (a : A) :
    ∃ b, mfderiv K J i y b = (show E from mfderiv Iₐ J f z a) := by
  obtain ⟨r,hr,hri,hir⟩ := smooth_retraction_at hi hd he
  have h₁ : (r ∘ f) z = y := by rw [Function.comp_apply,h₀]; exact hri.eq_of_nhds
  have h₂ : MDifferentiableAt J K r (f z) := by
    rw [h₀]
    exact hr.mdifferentiableAt (by simp)
  have h₃ : MDifferentiableAt K J i ((r ∘ f) z) := by
    rw [h₁]
    exact hi.mdifferentiableAt (by simp)
  have ht : Tendsto f (𝓝 z) (𝓝 (i y)) := h₀ ▸ hf.continuousAt.tendsto
  have heq : f =ᶠ[𝓝 z] i ∘ r ∘ f := by
    filter_upwards [hs,ht.eventually hir] with w hw he'
    exact (he' hw).symm
  refine ⟨mfderiv Iₐ K (r ∘ f) z a,?_⟩
  have hh := (h₃.hasMFDerivAt.comp z (h₂.comp z hf).hasMFDerivAt).congr_of_eventuallyEq heq
  refine Eq.symm ((DFunLike.congr_fun hh.mfderiv a).trans ?_)
  change (show E from mfderiv K J i ((r ∘ f) z) (mfderiv Iₐ K (r ∘ f) z a)) = _
  rw [h₁]


theorem retractions_of_embedding (hi : ContMDiff K J ∞ i)
    (hd : ∀ y, Function.Injective (mfderiv K J i y)) (he : Topology.IsEmbedding i) :
    LocalRetractions F E i := by
  intro z
  obtain ⟨r,hr,hri,hir⟩ := smooth_retraction_at (hi z) (hd z) he
  have hx : ∀ᶠ x in 𝓝 (i z), ContMDiffAt J K 2 r x :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (hr.of_le (by simp))
  exact ⟨r,hri.and ((hi z).continuousAt.eventually hx),hir⟩

end Differential


section Stabilizer

variable {G H X Y L F E A : Type*}
    [Group G] [TopologicalSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedSpace ℂ L] [IsScalarTower ℝ ℂ L] [FiniteDimensional ℂ L]
    [ChartedSpace L G] [LieGroup 𝓘(ℂ,L) ∞ G]
    [Group H] [TopologicalSpace H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [ChartedSpace F H] [IsManifold 𝓘(ℝ,F) ∞ H]
    [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [TopologicalSpace Y] [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [ChartedSpace A Y] [IsManifold 𝓘(ℝ,A) ∞ Y]
    [MulAction G X] [ContMDiffSMul 𝓘(ℝ,L) 𝓘(ℝ,E) ∞ G X]
    {i : Y → X} {j : H →* G}

local notation "JL" => 𝓘(ℝ,L)
local notation "JF" => 𝓘(ℝ,F)
local notation "JE" => 𝓘(ℝ,E)
local notation "JA" => 𝓘(ℝ,A)

/-- Lemma 5.16 in differential form. Only the ambient group needs
the exponential theorem. The stabilizer can have any number of
components, and its differential is needed only at the identity. -/
theorem stabilizer_tangent_iff (hi : ContMDiff JA JE ∞ i)
    (hdi : ∀ y, Function.Injective (mfderiv JA JE i y))
    (hei : Topology.IsClosedEmbedding i)
    (hj : ContMDiffAt JF JL ∞ j 1) (hdj : Function.Injective (mfderiv JF JL j 1))
    (hej : Topology.IsEmbedding j)
    (hs : ∀ g : G, g ∈ range j ↔ (fun x : X => g • x) '' range i = range i)
    (a : L) :
    (∃ b : F, mfderiv JF JL j 1 b = a) ↔
      ∀ y, ∃ v, mfderiv JA JE i y v = fundamental G L E (i y) a := by
  let _ := ActionFlow.realLie (L := L) (G := G)
  let _ := FiniteDimensional.completeSpace ℝ A
  let _ := FiniteDimensional.trans ℝ ℂ L
  constructor
  · rintro ⟨b,rfl⟩ y
    let f := fun g : G => g⁻¹ • i y
    have hf : MDifferentiable JL JE f :=
      (smooth_inverse_orbit (K := G) (L := L) (E := E) (i y)).mdifferentiable (by simp)
    have hd := hj.mdifferentiableAt (by simp)
    have h₀ : (f ∘ j) 1 = i y := by simp [f]
    have hh : ∀ᶠ g in 𝓝 (1 : H), (f ∘ j) g ∈ range i := by
      filter_upwards with g
      have hp := (hs ((j g)⁻¹)).mp ⟨g⁻¹,map_inv j g⟩
      exact hp.subset ⟨i y,mem_range_self y,rfl⟩
    obtain ⟨v,hv⟩ := differential_in_embedding ((hf _).comp 1 hd) h₀ hh
      (hi y) (hdi y) hei.isEmbedding b
    refine ⟨v,hv.trans ?_⟩
    rw [mfderiv_comp 1 (hf _) hd]
    change (show E from mfderiv JL JE f (j 1) (mfderiv JF JL j 1 b)) = _
    rw [map_one]
    rfl
  · intro h
    let q := ActionFlow.exponential G a
    have hv := (smooth_fundamental (K := G) (Y := X) (E := E) a).of_le
      (show (1 : ℕ∞ω) ≤ ∞ by simp)
    have hh := (stabilizer_iff_tangent (V := fun x : X => fundamental G L E x a)
      (hi.of_le (by simp)) (retractions_of_embedding hi hdi hei.isEmbedding)
      hei.isClosed_range hv q.flow q.flow_zero q.flow_inv (q.isIntegralCurve (E := E))).mpr h
    have hp : ∀ᶠ t in 𝓝 (0 : ℝ), q.path t ∈ range j := by
      filter_upwards with t
      obtain ⟨g,hg⟩ := (hs ((q.path t)⁻¹)).mpr (hh t)
      exact ⟨g⁻¹,by rw [map_inv,hg,inv_inv]⟩
    obtain ⟨b,hb⟩ := differential_in_embedding q.velocity.mdifferentiableAt
      (q.zero.trans (map_one j).symm) hp hj hdj hej 1
    refine ⟨b,hb.trans ?_⟩
    rw [q.velocity.mfderiv]
    exact one_smul ℝ a


/-- Lemma 5.16 as an equality of sets of infinitesimal fields. -/
theorem stabilizer_image (hi : ContMDiff JA JE ∞ i)
    (hdi : ∀ y, Function.Injective (mfderiv JA JE i y))
    (hei : Topology.IsClosedEmbedding i)
    (hj : ContMDiffAt JF JL ∞ j 1) (hdj : Function.Injective (mfderiv JF JL j 1))
    (hej : Topology.IsEmbedding j)
    (hs : ∀ g : G, g ∈ range j ↔ (fun x : X => g • x) '' range i = range i) :
    range (fun (b : F) (x : X) => fundamental G L E x (mfderiv JF JL j 1 b)) =
      {V : X → E | V ∈ range (fun (a : L) (x : X) => fundamental G L E x a) ∧
        ∀ y, ∃ v, mfderiv JA JE i y v = V (i y)} := by
  ext V
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨⟨mfderiv JF JL j 1 b,rfl⟩,
      (stabilizer_tangent_iff hi hdi hei hj hdj hej hs _).mp ⟨b,rfl⟩⟩
  · rintro ⟨⟨a,rfl⟩,ha⟩
    obtain ⟨b,hb⟩ := (stabilizer_tangent_iff hi hdi hei hj hdj hej hs a).mpr ha
    exact ⟨b,funext fun x => congrArg (fundamental G L E x) hb⟩


/-- For a coefficient in the reduced Lie algebra, both the Higgs
normal class and the vertical defect of any lifted tangent vanish. -/
theorem stabilizer_normal_zero (hi : ContMDiff JA JE ∞ i)
    (hdi : ∀ y, Function.Injective (mfderiv JA JE i y))
    (hei : Topology.IsClosedEmbedding i)
    (hj : ContMDiffAt JF JL ∞ j 1) (hdj : Function.Injective (mfderiv JF JL j 1))
    (hej : Topology.IsEmbedding j)
    (hs : ∀ g : G, g ∈ range j ↔ (fun x : X => g • x) '' range i = range i)
    (a : L) (ha : ∃ b : F, mfderiv JF JL j 1 b = a) (y : Y)
    (w : TangentSpace JA y) :
    let d := (mfderiv JA JE i y).toLinearMap
    d.range.mkQ (fundamental G L E (i y) a) = 0 ∧
      d.range.mkQ (d w - (show TangentSpace JE (i y) from fundamental G L E (i y) a)) = 0 := by
  obtain ⟨v,hv⟩ := (stabilizer_tangent_iff hi hdi hei hj hdj hej hs a).mp ha y
  dsimp only
  constructor
  · exact (Submodule.Quotient.mk_eq_zero _).2 ⟨v,hv⟩
  · apply (Submodule.Quotient.mk_eq_zero _).2
    exact ⟨w-v,by rw [map_sub]; exact congrArg (_ - ·) hv⟩

end Stabilizer
end NonlinearBKNMorphism.Subfibrations
