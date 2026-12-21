import NonlinearBKNMorphism.Geometry.Graphs.ChartRegularity
import NonlinearBKNMorphism.Geometry.Correspondence.IntegrableAtlas

/-! # Complex charts from a pair of pseudo-holomorphic maps -/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.ComplexCoordinates

open Filter
open scoped Manifold ContDiff Topology


private theorem post_clm {D E F X : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace X] [ChartedSpace D X] {x : X} {g : X → E}
    (hg : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ g x) (p : E →L[ℝ] F) (v : D) :
    p (realD D E g x v) = realD D F (p ∘ g) x v := by
  rw [realD_comp x p.differentiableAt.mdifferentiableAt (hg.mdifferentiableAt (by simp)),
    realD_model,p.hasFDerivAt.fderiv]
  rfl

private theorem pair_realD {B D V X : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace X] [ChartedSpace D X] {x : X} {g : X → B} {h : X → V}
    (hg : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ g x)
    (hh : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,V) ∞ h x) (v : D) :
    realD D (B × V) (fun y => (g y,h y)) x v = (realD D B g x v,realD D V h x v) := by
  have h := hg.prodMk_space hh
  exact Prod.ext (post_clm h (ContinuousLinearMap.fst ℝ B V) v)
    (post_clm h (ContinuousLinearMap.snd ℝ B V) v)

universe u v w z

variable {D A B : Type u} {E G : Type*} {X : Type v} {Y : Type w} {Z : Type z}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
  [IsScalarTower ℝ ℂ G] [FiniteDimensional ℂ G]
  [TopologicalSpace X] [ChartedSpace D X] [IsManifold 𝓘(ℝ,D) ∞ X]
  [TopologicalSpace Y] [ChartedSpace A Y] [TopologicalSpace Z] [ChartedSpace B Z]
  {J : X → D →ₗ[ℝ] D} {K : Y → A →ₗ[ℝ] A} {L : Z → B →ₗ[ℝ] B}

local notation "IX" => 𝓘(ℝ,D)

theorem cover_of_joint_injection (C : Cover K E) (T : Cover L G)
    (hC : C.Smooth) (hT : T.Smooth)
    {f : X → Y} {g : X → Z}
    (hf : ContMDiff IX 𝓘(ℝ,A) ∞ f) (hg : ContMDiff IX 𝓘(ℝ,B) ∞ g)
    (hi : ∀ x, Function.Injective (fun v => (realD D A f x v, realD D B g x v)))
    (h : ∀ x v, realD D A f x (J x v) = K (f x) (realD D A f x v))
    (k : ∀ x v, realD D B g x (J x v) = L (g x) (realD D B g x v)) :
    ∃ U : Cover J (Model D), U.Smooth := by
  have local_chart_at (x : X) :
      ∃ c : Chart J (Model D), x ∈ c.e.source ∧
        ContMDiffOn IX 𝓘(ℝ,Model D) ∞ c.e c.e.source := by
    let a := C.atPoint (f x)
    let b := T.atPoint (g x)
    let s := f ⁻¹' a.e.source ∩ g ⁻¹' b.e.source
    have ho : IsOpen s := (a.e.open_source.preimage hf.continuous).inter
      (b.e.open_source.preimage hg.continuous)
    have hx : x ∈ s := ⟨C.mem _,T.mem _⟩
    let w := fun y => (a.e (f y),b.e (g y))
    have ha (z : X) (hz : z ∈ s) :
        ContMDiffAt IX 𝓘(ℝ,E) ∞ (a.e ∘ f) z :=
      ((hC _).contMDiffAt (a.e.open_source.mem_nhds hz.1)).comp z (hf z)
    have hb (z : X) (hz : z ∈ s) :
        ContMDiffAt IX 𝓘(ℝ,G) ∞ (b.e ∘ g) z :=
      ((hT _).contMDiffAt (b.e.open_source.mem_nhds hz.2)).comp z (hg z)
    have hw (z : X) (hz : z ∈ s) :
        ContMDiffAt IX 𝓘(ℝ,E × G) ∞ w z := (ha z hz).prodMk_space (hb z hz)
    have he (z : X) (hz : z ∈ s) (v : D) :
        realD D (E × G) w z v =
          (realD A E a.e (f z) (realD D A f z v),
           realD B G b.e (g z) (realD D B g z v)) := by
      have e := pair_realD (ha z hz) (hb z hz) v
      rw [realD_comp z ((a.forward _ hz.1).mdifferentiableAt one_ne_zero)
        ((hf z).mdifferentiableAt (by simp)),
        realD_comp z ((b.forward _ hz.2).mdifferentiableAt one_ne_zero)
          ((hg z).mdifferentiableAt (by simp))] at e
      exact e
    have hc (z : X) (hz : z ∈ s) (v : D) :
        realD D (E × G) w z (J z v) = Complex.I • realD D (E × G) w z v := by
      rw [he z hz,he z hz,h,k,a.cr _ hz.1,b.cr _ hz.2]
      rfl
    have hinj : Function.Injective (realD D (E × G) w x) := by
      intro v u h
      rw [he x hx,he x hx] at h
      exact hi x (Prod.ext ((a.left hx.1).injective (congrArg Prod.fst h))
        ((b.left hx.2).injective (congrArg Prod.snd h)))
    obtain ⟨p,hp⟩ := projection (realD D (E × G) w x) hinj (fun v => ⟨J x v, hc x hx v⟩)
    have hw' := (hw x hx).mdifferentiableAt (by simp)
    have hg' (y : X) (hy : y ∈ s) : ContMDiffAt IX 𝓘(ℝ,Model D) ∞ (p ∘ w) y :=
      (contMDiffAt_iff_contDiffAt.mpr (p.restrictScalars ℝ).contDiff.contDiffAt).comp y (hw y hy)
    have bij : Function.Bijective (realD D (Model D) (p ∘ w) x) := by
      rw [show (realD D (Model D) (p ∘ w) x : D → Model D) = _ from funext (realD_proj p hw')]
      exact hp
    have hcr : ∀ᶠ z in 𝓝 x, ∀ v, realD D (Model D) (p ∘ w) z (J z v) =
        Complex.I • realD D (Model D) (p ∘ w) z v := by
      filter_upwards [ho.eventually_mem hx] with z hz v
      have hz' := (hw z hz).mdifferentiableAt (by simp)
      rw [realD_proj p hz',realD_proj p hz',hc z hz,map_smul]
    obtain ⟨c,hx',ht⟩ := local_chart (ho.mem_nhds hx) ((hg' x hx).of_le (by simp)) bij hcr
    refine ⟨c,hx',ContMDiffOn.congr ?_ (fun z hz => (ht z hz).2)⟩
    exact fun z hz => (hg' z (ht z hz).1).contMDiffWithinAt
  choose c hx hc using local_chart_at
  exact ⟨⟨c,hx⟩,hc⟩

end NonlinearBKNMorphism.Graphs.ComplexCoordinates
