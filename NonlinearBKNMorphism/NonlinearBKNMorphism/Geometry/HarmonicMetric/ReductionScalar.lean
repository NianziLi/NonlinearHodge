import NonlinearBKNMorphism.Geometry.KahlerFibrations.ReductionConnection
import NonlinearBKNMorphism.Geometry.Subfibrations.HolomorphicRegularity
import NonlinearBKNMorphism.Geometry.HarmonicMetric.PolarizedConnection

/-!
# Smooth descent through the principal reduction

For an associated holomorphic quotient, local representatives in the
complex principal bundle can be changed to smooth representatives in
its real reduction. This descends an invariant real function on the
model fiber, without choosing separate associated-bundle charts.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Principal

open Filter Set Subfibrations NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
open NzLean.RelativelyKahlerFibrations.Lemma426
open scoped Manifold ContDiff Topology

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option maxSynthPendingDepth 12

variable {S H P : ComplexManifold.{0}} [Group H.carrier]
  {J K R W : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace R] [ChartedSpace W R]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}
  {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [MulAction H.carrier Y]
  [TopologicalSpace X] [ChartedSpace (S.model × E) X]
  (Q : AssociatedQuotient π E (S.model × E) Y X)
  (i : WeakReduction π J K W R)

local notation "B" => S.model
local notation "T" => P.model
local notation "G" => H.model
local notation "A" => S.model × E

/-- Existence of a representative and the exact orbit relation in the
real reduction. No assumption on the action kernel is necessary. -/
theorem representative (x : X) : ∃ (r : R) (y : Y), Q.q (i.inc r,y) = x := by
  obtain ⟨p,y,_,_,h⟩ := Q.sections x
  obtain ⟨O,s,τ,_,ho,hs,_⟩ := i.bundle.frames (π.proj (p x))
  let r := s (π.proj (p x))
  have hp : π.proj (i.inc r) = π.proj (p x) := (i.over r).trans (hs _ ho).1
  obtain ⟨g,hg,_⟩ := π.torsor (i.inc r) (p x) hp
  exact ⟨r,g • y x,((Q.orbits (i.inc r) (g • y x) (p x) (y x)).mpr
    ⟨g,hg.symm,rfl⟩).trans h.self_of_nhds⟩

theorem same_representative (r r' : R) (y y' : Y) :
    Q.q (i.inc r,y) = Q.q (i.inc r',y') ↔
      ∃ k : J, r' = i.bundle.act (r,k) ∧ y = i.hom k • y' := by
  constructor
  · intro h
    have hb : i.bundle.proj r = i.bundle.proj r' := by
      have he := congrArg Q.f h
      simp only [Q.over, i.over] at he
      exact he
    obtain ⟨k,hk,_⟩ := i.bundle.torsor r r' hb
    obtain ⟨g,hg,hy⟩ := (Q.orbits (i.inc r) y (i.inc r') y').mp h
    obtain ⟨t,_,ht⟩ := π.torsor (i.inc r) (i.inc r')
      ((i.over r).trans (hb.trans (i.over r').symm))
    have hkg : i.hom k = g :=
      (ht (i.hom k) ((i.intertwines r k).symm.trans (congrArg i.inc hk))).trans
        (ht g hg.symm).symm
    refine ⟨k,hk.symm,?_⟩
    rw [hkg]
    exact hy
  · rintro ⟨k,hk,hy⟩
    exact (Q.orbits (i.inc r) y (i.inc r') y').mpr
      ⟨i.hom k,(congrArg i.inc hk).trans (i.intertwines r k),hy⟩

variable (w : Y → ℝ) (hi : ∀ k : J, ∀ y : Y, w (i.hom k • y) = w y)

def descend (x : X) : ℝ := w (representative Q i x).choose_spec.choose

include hi in
theorem descend_eval (r : R) (y : Y) :
    descend Q i w (Q.q (i.inc r,y)) = w y := by
  let h := representative Q i (Q.q (i.inc r,y))
  obtain ⟨k,_,he⟩ := (same_representative Q i _ r _ y).mp h.choose_spec.choose_spec
  exact (congrArg w he).trans (hi k y)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 Y]

include Q in
private theorem smooth_action :
    ContMDiff ((𝓘(ℝ,G)).prod (𝓘(ℝ,E))) 𝓘(ℝ,E) ∞
      (fun t : H.carrier × Y => t.1 • t.2) := by
  let _ : ChartedSpace (G × E) (H.carrier × Y) := prodChartedSpace G H.carrier E Y
  have h := Q.actionHol
  rw [← modelWithCornersSelf_prod] at h ⊢
  let _ : IsManifold 𝓘(ℂ,G × E) 1 (H.carrier × Y) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod H.carrier Y
  exact smooth_of_complex (holomorphic_smooth h)

variable [LieGroup 𝓘(ℂ,H.model) ∞ H.carrier]

private theorem smooth_product :
    ContMDiff ((𝓘(ℝ,G)).prod (𝓘(ℝ,G))) 𝓘(ℝ,G) ∞
      (fun t : H.carrier × H.carrier => t.1 * t.2) := by
  let _ : ChartedSpace (G × G) (H.carrier × H.carrier) := prodChartedSpace G H.carrier G H.carrier
  have h : ContMDiff ((𝓘(ℂ,G)).prod (𝓘(ℂ,G))) 𝓘(ℂ,G) ∞
      (fun t : H.carrier × H.carrier => t.1 * t.2) := contMDiff_mul _ _
  rw [← modelWithCornersSelf_prod] at h ⊢
  let _ : IsManifold 𝓘(ℂ,G × G) 1 (H.carrier × H.carrier) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod H.carrier H.carrier
  exact smooth_of_complex h

/-- A local lift through the real reduction, produced from the principal
coordinates of the two given bundles. -/
theorem smooth_representative (x : X) :
    ∃ (r : X → R) (a : X → Y), ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,W) ∞ r x ∧
      ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,E) ∞ a x ∧ ∀ᶠ z in 𝓝 x, Q.q (i.inc (r z),a z) = z := by
  obtain ⟨p,y,hp,hy,he⟩ := Q.sections x
  let f := π.proj ∘ p
  have hf : ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f x :=
    (smoothAt_of_complex (π.regularProj _)).comp x hp
  obtain ⟨O,s,τ,ho,hx,hs,_⟩ := i.bundle.frames (f x)
  obtain ⟨U,b,d,hu,hx',_,hd⟩ := π.frames (f x)
  let r := s ∘ f
  let p' := i.inc ∘ r
  have hr : ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,W) ∞ r x := (hs _ hx).2.1.comp x hf
  have hp' := (i.smooth _).comp x hr
  have hπ : ∀ᶠ z in 𝓝 x, π.proj (p' z) = f z := by
    filter_upwards [hf.continuousAt.eventually (ho.eventually_mem hx)] with z hz
    exact (i.over _).trans (hs _ hz).1
  let k := fun z => (d (p' z))⁻¹ * d (p z)
  have hk : ContMDiffAt 𝓘(ℝ,A) 𝓘(ℝ,G) ∞ k x := by
    have h₀ := (smoothAt_of_complex (hd (p' x) (hπ.self_of_nhds.symm ▸ hx')).2).comp x hp'
    have h₁ := (smoothAt_of_complex (hd (p x) hx').2).comp x hp
    have h₂ := (smoothAt_of_complex (contMDiff_inv 𝓘(ℂ,G) ∞ («G» := H.carrier) _)).comp x h₀
    exact (smooth_product (H := H) _).comp x (h₂.prodMk h₁)
  refine ⟨r,fun z => k z • y z,hr,(smooth_action Q _).comp x (hk.prodMk hy),?_⟩
  filter_upwards [hπ,he,hf.continuousAt.eventually (hu.eventually_mem hx')] with z hz hz' hu'
  refine Eq.trans ((Q.orbits (p' z) _ (p z) (y z)).mpr ⟨k z,?_,rfl⟩) hz'
  have h := (hd (p' z) (hz.symm ▸ hu')).1
  rw [hz] at h
  unfold k
  refine Eq.trans ?_ (congrArg (fun t => π.act (t,(d (p' z))⁻¹ * d (p z))) h)
  rw [π.rightMul,mul_inv_cancel_left]
  exact (hd (p z) hu').1.symm

include hi in
theorem descend_smooth (hw : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ w) :
    ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,ℝ) ∞ (descend Q i w) := by
  intro x
  obtain ⟨r,a,_,ha,he⟩ := smooth_representative Q i x
  refine ((hw _).comp x ha).congr_of_eventuallyEq ?_
  filter_upwards [he] with z hz
  exact (congrArg (descend Q i w) hz.symm).trans (descend_eval Q i w hi _ _)

end NonlinearBKNMorphism.Polarized.Principal
