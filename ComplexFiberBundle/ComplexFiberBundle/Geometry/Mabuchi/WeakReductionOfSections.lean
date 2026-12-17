import ComplexFiberBundle.Geometry.KahlerFibrations.PrincipalAxes
import ComplexFiberBundle.Geometry.Mabuchi.ReductionParametrization

noncomputable section

open Set Filter
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426 (PrincipalAtlas)

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {S H P : ComplexManifold.{0}} [Group H.carrier]
  [NormedSpace ℝ S.model] [NormedSpace ℝ H.model] [NormedSpace ℝ P.model]

/-- Forget complex linearity while retaining the given projection, action
and local principal frames. -/
def realPrincipal [IsScalarTower ℝ ℂ S.model] [IsScalarTower ℝ ℂ H.model]
    [IsScalarTower ℝ ℂ P.model]
    (π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier) :
    PrincipalAtlas ℝ S.model H.model P.model S.carrier H.carrier P.carrier where
  proj := π.proj
  act := π.act
  regularProj p := by
    have h := π.regularProj p
    rw [contMDiffAt_iff] at h ⊢
    exact ⟨h.1,h.2.restrict_scalars ℝ⟩
  regularAct q := by
    have h := π.regularAct q
    rw [contMDiffAt_iff] at h ⊢
    exact ⟨h.1,h.2.restrict_scalars ℝ⟩
  rightOne := π.rightOne
  rightMul := π.rightMul
  over := π.over
  torsor := π.torsor
  frames s := by
    obtain ⟨U,b,r,ho,hs,hb,hr⟩ := π.frames s
    refine ⟨U,b,r,ho,hs,fun y hy => ⟨(hb y hy).1,?_,(hb y hy).2.2⟩,
      fun p hp => ⟨(hr p hp).1,?_⟩⟩
    · have h := (hb y hy).2.1
      rw [contMDiffAt_iff] at h ⊢
      exact ⟨h.1,h.2.restrict_scalars ℝ⟩
    · have h := (hr p hp).2
      rw [contMDiffAt_iff] at h ⊢
      exact ⟨h.1,h.2.restrict_scalars ℝ⟩

/-- The multiplier of an arbitrary smooth section is smooth along all
fibers over a neighborhood of its center. -/
theorem smoothMultiplier [LieGroup 𝓘(ℝ,H.model) ∞ H.carrier]
    (A : PrincipalAtlas ℝ S.model H.model P.model S.carrier H.carrier P.carrier)
    {s : S.carrier} {σ : S.carrier → P.carrier}
    (hσ : ∀ᶠ y in 𝓝 s, ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,P.model) ∞ σ y ∧ A.proj (σ y) = y) :
    ∃ τ : P.carrier → H.carrier, ∀ᶠ y in 𝓝 s,
      (∀ g, τ (A.act (σ y,g)) = g) ∧
      ∀ p, A.proj p = y → ContMDiffAt 𝓘(ℝ,P.model) 𝓘(ℝ,H.model) ∞ τ p ∧
        A.act (σ y,τ p) = p := by
  obtain ⟨U,b,r,ho,hs,hb,hr⟩ := A.frames s
  let τ := fun p => (r (σ (A.proj p)))⁻¹ * r p
  refine ⟨τ,?_⟩
  filter_upwards [ho.mem_nhds hs,hσ] with y hy h
  have hsy : A.proj (σ y) ∈ U := h.2.symm ▸ hy
  have he : A.act (b y,r (σ y)) = σ y := by
    have hv := (hr _ hsy).1
    rwa [h.2] at hv
  constructor
  · intro g
    have hv : r (A.act (σ y,g)) = r (σ y) * g := by
      calc
        _ = r (A.act (A.act (b y,r (σ y)),g)) := by rw [he]
        _ = _ := by rw [A.rightMul]; exact (hb y hy).2.2 _
    dsimp only [τ]
    rw [A.over,h.2,hv,inv_mul_cancel_left]
  · intro p hp
    have hpU : A.proj p ∈ U := hp.symm ▸ hy
    constructor
    · have hv : ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,H.model) ∞ (r ∘ σ) (A.proj p) := by
        rw [hp]
        exact (hr _ hsy).2.comp y h.1
      exact ((hv.comp p (A.regularProj p)).inv).mul (hr _ hpU).2
    · have hrec : A.act (b y,r p) = p := by
        have hv := (hr p hpU).1
        rwa [hp] at hv
      dsimp only [τ]
      rw [hp]
      calc
        _ = A.act (A.act (b y,r (σ y)),(r (σ y))⁻¹ * r p) := by rw [he]
        _ = p := by rw [A.rightMul,mul_inv_cancel_left,hrec]

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

variable {S H P : ComplexManifold.{0}} [Group H.carrier]
  {A : PrincipalAtlas ℝ S.model H.model P.model S.carrier H.carrier P.carrier}
  {K : Subgroup H.carrier} {R : Set P.carrier}
  {D : Submodule ℝ H.model} [ChartedSpace D K]

namespace AdaptedFrames

/-- Build the reduced bundle on the actual subset of the ambient principal
space. Its action, projection and smooth structure all restrict those on P. -/
theorem principal
    (h : AdaptedFrames (S := S) (H := H) (P := P) A K R)
    (hk : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,H.model) ∞ K.subtype)
    (hret : LocalRetractions (H := H) K D)
    [ChartedSpace (S.model × D) R]
    (hM : Parametrized.Realizes P.model (S.model × D) R) :
    ∃ B : PrincipalAtlas ℝ S.model D (S.model × D) S.carrier K R,
      (∀ r : R, A.proj r.val = B.proj r) ∧
      ∀ (r : R) (k : K), (B.act (r,k)).val = A.act (r.val,k.val) := by
  classical
  have mem (r : R) (k : K) : A.act (r.val,k.val) ∈ R := by
    obtain ⟨σ,τ,hσ⟩ := h (A.proj r.val)
    exact hσ.self_of_nhds.closed r rfl k
  let b := A.proj ∘ (Subtype.val : R → P.carrier)
  let a : R × K → R := fun z => ⟨A.act (z.1.val,z.2.val),mem _ _⟩
  have hb : ContMDiff 𝓘(ℝ,S.model × D) 𝓘(ℝ,S.model) ∞ b := A.regularProj.comp hM.smooth
  have ha : ContMDiff ((𝓘(ℝ,S.model × D)).prod (𝓘(ℝ,D))) 𝓘(ℝ,S.model × D) ∞ a := by
    intro z
    apply hM.lift
    exact (A.regularAct.comp ((hM.smooth.comp contMDiff_fst).prodMk (hk.comp contMDiff_snd))) z
  refine ⟨{ proj := b
            act := a
            regularProj := hb
            regularAct := ha
            rightOne := fun r => Subtype.ext (A.rightOne r.val)
            rightMul := fun r k l => Subtype.ext (A.rightMul r.val k.val l.val)
            over := fun r k => A.over r.val k.val
            torsor := ?_
            frames := ?_ },fun _ => rfl,fun _ _ => rfl⟩
  · intro r s e
    obtain ⟨σ,τ,hσ⟩ := h (b r)
    obtain ⟨k,hk',hu⟩ := hσ.self_of_nhds.unique r s rfl e.symm
    exact ⟨k,Subtype.ext hk',fun l he => hu l (congrArg Subtype.val he)⟩
  · intro s
    obtain ⟨σ,τ,hσ⟩ := h s
    obtain ⟨U,hu,ou,hs⟩ := mem_nhds_iff.mp hσ
    let c : S.carrier → R := fun y =>
      if hy : y ∈ U then ⟨σ y,(hu hy).mem⟩ else ⟨σ s,(hu hs).mem⟩
    have ec (y : S.carrier) (hy : y ∈ U) : (c y).val = σ y := by simp only [c,dite_eq_left hy]
    let d := toGroup (H := H) K ∘ τ ∘ (Subtype.val : R → P.carrier)
    refine ⟨U,c,d,ou,hs,?_,?_⟩
    · intro y hy
      refine ⟨?_,?_,?_⟩
      · change A.proj (c y).val = y
        rw [ec y hy]
        exact (hu hy).proj
      · apply hM.lift
        exact (hu hy).smooth.congr_of_eventuallyEq ((ou.eventually_mem hy).mono ec)
      · intro k
        apply Subtype.ext
        change (toGroup (H := H) K (τ (A.act ((c y).val,k.val)))).val = k.val
        rw [ec y hy,(hu hy).inv]
        exact toGroup_val (H := H) k.property
    · intro r hr
      have m (t : R) (ht : b t ∈ U) : τ t.val ∈ K := (hu ht).ratio t rfl
      constructor
      · apply Subtype.ext
        change A.act ((c (b r)).val,(toGroup (H := H) K (τ r.val)).val) = r.val
        rw [ec _ hr,toGroup_val (H := H) (m r hr)]
        exact ((hu hr).point r.val rfl).2
      · exact coord_smooth (H := H) hret
          (((hu hr).point r.val rfl).1.comp r (hM.smooth r))
          ((hb r).continuousAt.eventually (ou.eventually_mem hr) |>.mono m)

end AdaptedFrames

/-- A family of smooth reduced frames determines a weak reduction on the
subset, with the prescribed inclusion and without a tangent hypothesis
on that subset. -/
theorem weakReductionOfSections
    [IsManifold 𝓘(ℝ,D) ∞ K] [LieGroup 𝓘(ℝ,H.model) ∞ H.carrier]
    (π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier)
    (hk : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,H.model) ∞ K.subtype)
    (hret : LocalRetractions (H := H) K D)
    (sec : ∀ x : S.carrier, ∃ σ : S.carrier → P.carrier, ∀ᶠ y in 𝓝 x,
      ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,P.model) ∞ σ y ∧ π.proj (σ y) = y ∧
      ∀ p, π.proj p = y → (p ∈ R ↔ ∃ k : K, π.act (σ y,k.val) = p)) :
    ∃ (_c : ChartedSpace (S.model × D) R) (_m : IsManifold 𝓘(ℝ,S.model × D) ∞ R)
      (i : WeakReduction (S := S) (H := H) (P := P) π K D (S.model × D) R),
      i.inc = Subtype.val ∧ i.hom = K.subtype := by
  let B := realPrincipal (S := S) (H := H) (P := P) π
  have h : AdaptedFrames (S := S) (H := H) (P := P) B K R := by
    intro x
    obtain ⟨σ,hσ⟩ := sec x
    obtain ⟨τ,hτ⟩ := smoothMultiplier (S := S) (H := H) (P := P) B
      (σ := σ) (hσ.mono fun _ hy => ⟨hy.1,hy.2.1⟩)
    refine ⟨σ,τ,?_⟩
    filter_upwards [hσ,hτ] with y hy ht
    exact ⟨hy.1,hy.2.1,hy.2.2,ht.1,ht.2⟩
  obtain ⟨c,hM⟩ := (h.parametrized hk hret).realize
  obtain ⟨a,hb,ha⟩ := h.principal hk hret hM
  exact ⟨c,hM.manifold,⟨K.subtype,hk,a,Subtype.val,hM.smooth,hM.immersion,hb,ha⟩,rfl,rfl⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
