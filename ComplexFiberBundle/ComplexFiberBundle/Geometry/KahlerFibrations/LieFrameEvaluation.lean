import ComplexFiberBundle.Geometry.KahlerFibrations.LieFramePrincipal

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {𝕜 B E S X Y H F : Type} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace S] [ChartedSpace B S] [TopologicalSpace X] [TopologicalSpace Y]
  [Group F] [Group H] [TopologicalSpace H] [ChartedSpace E H]
  {ρ : F →* (Y ≃ₜ Y)} {f : X → S} {A : FrameAtlas ρ f}

namespace LieFrames
variable (D : LieFrames 𝕜 B E H A)
local notation "IB" => 𝓘(𝕜,B)
local notation "J" => 𝓘(𝕜,E)
local notation "M" => 𝓘(𝕜,B × E)
local notation "U" => ModelWithCorners.prod 𝓘(𝕜,B) (𝓘(𝕜,E))

theorem move_ev (p : D.Total) (g : H) (y : Y) :
    D.ev (D.move p g,y) = D.ev (p,ρ (D.e g) y) := rfl

theorem frame_ext {p q : D.Total} (hb : D.base p = D.base q)
    (he : ∀ y, D.ev (p,y) = D.ev (q,y)) : p = q := congrArg Total.mk (A.frame_ext hb he)

theorem move_ev_coord (i : S) (p : D.Total) (hp : D.base p ∈ A.U i) (y : Y) :
    D.ev (p,y) = A.j i (D.base p) (ρ (D.e (D.coord i p)) y) := by
  have h := D.product_ev i (D.base p,D.coord i p) hp y
  rw [D.extend_coord _ _ hp] at h
  exact h

theorem evaluation_over (p : D.Total) (y : Y) : f (D.ev (p,y)) = D.base p :=
  A.ev_over p.frame y

theorem evaluation_orbits (p : D.Total) (y : Y) (q : D.Total) (w : Y) :
    D.ev (p,y) = D.ev (q,w) ↔ ∃ g : H, q = D.move p g ∧ y = ρ (D.e g) w := by
  constructor
  · intro h
    have hp := (D.evaluation_over p y).symm.trans
      ((congrArg f h).trans (D.evaluation_over q w))
    obtain ⟨u,hu⟩ := A.transitive p.frame q.frame hp
    have eq : q = D.move p (D.e.symm u) := by
      change q = Total.mk (A.act p.frame (D.e (D.e.symm u)))
      rw [D.e.apply_symm_apply,hu]
    refine ⟨_,eq,A.inj p.frame ?_⟩
    rw [eq] at h
    exact h
  · rintro ⟨g,rfl,rfl⟩
    rfl

variable [LieGroup 𝓘(𝕜,E) ∞ H]
    {T V : Type} [NormedAddCommGroup T] [NormedSpace 𝕜 T] [ChartedSpace T X]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [ChartedSpace V Y]

theorem regular_evaluation (h : RegularFrames 𝕜 B T V A)
    (ha : ContMDiff (ModelWithCorners.prod J 𝓘(𝕜,V)) 𝓘(𝕜,V) ∞
      (fun u : H × Y => ρ (D.e u.1) u.2)) :
    ContMDiff (ModelWithCorners.prod M 𝓘(𝕜,V)) 𝓘(𝕜,T) ∞ D.ev := by
  intro z
  let i := D.base z.1
  let c := fun w : D.Total × Y => (D.base w.1,ρ (D.e (D.coord i w.1)) w.2)
  have h₀ : ContMDiffAt (ModelWithCorners.prod M 𝓘(𝕜,V)) U ∞
      (D.product i ∘ Prod.fst) z :=
    (D.smooth_product_center z.1).comp z contMDiffAt_fst
  have hc : ContMDiffAt (ModelWithCorners.prod M 𝓘(𝕜,V))
      (ModelWithCorners.prod IB 𝓘(𝕜,V)) ∞ c z :=
    h₀.fst.prodMk ((ha _).comp z (h₀.snd.prodMk contMDiffAt_snd))
  apply ((h.2.1 i i (A.hcover i) (c z).2).comp z hc).congr_of_eventuallyEq
  filter_upwards [((D.smooth_base.continuous.comp continuous_fst).tendsto z).eventually
    ((A.hU i).mem_nhds (A.hcover _))] with w hw
  exact D.move_ev_coord i w.1 hw w.2

theorem evaluation_sections (h : RegularFrames 𝕜 B T V A) (x : X) :
    ∃ (p : X → D.Total) (y : X → Y), ContMDiffAt 𝓘(𝕜,T) M ∞ p x ∧
      ContMDiffAt 𝓘(𝕜,T) 𝓘(𝕜,V) ∞ y x ∧ ∀ᶠ z in 𝓝 x, D.ev (p z,y z) = z := by
  let i := f x
  refine ⟨D.sectionAt i ∘ f,A.r i,(D.section_reg i i (A.hcover i)).comp x (h.1 x),
    h.2.2 i x (A.hcover i),?_⟩
  filter_upwards [(A.hf.tendsto x).eventually ((A.hU i).mem_nhds (A.hcover i))] with z hz
  exact (D.section_ev i (f z) hz _).trans (A.hi i z hz)

theorem evaluation_quotient (h : RegularFrames 𝕜 B T V A)
    (ha : ContMDiff (ModelWithCorners.prod J 𝓘(𝕜,V)) 𝓘(𝕜,V) ∞
      (fun u : H × Y => ρ (D.e u.1) u.2)) : IsQuotientMap D.ev := by
  have hc := (D.regular_evaluation h ha).continuous
  have hs : Function.Surjective D.ev := by
    intro x
    obtain ⟨p,y,_,_,he⟩ := D.evaluation_sections h x
    exact ⟨(p x,y x),he.self_of_nhds⟩
  refine ⟨isCoinducing_iff.mpr (fun W => ⟨fun hW => ?_,fun hW => hW.preimage hc⟩),hs⟩
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨p,y,hp,hy,he⟩ := D.evaluation_sections h x
  have ht := hp.continuousAt.tendsto.prodMk_nhds hy.continuousAt.tendsto
  have hw : (p x,y x) ∈ D.ev ⁻¹' W := by
    change D.ev (p x,y x) ∈ W
    rwa [he.self_of_nhds]
  filter_upwards [ht (hW.mem_nhds hw),he] with z hz hz'
  rw [← hz']
  exact hz

end LieFrames
end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
