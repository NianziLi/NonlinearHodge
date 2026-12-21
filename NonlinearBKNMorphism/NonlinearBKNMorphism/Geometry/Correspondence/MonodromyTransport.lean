import NonlinearBKNMorphism.Geometry.Correspondence.MonodromyConnection
import NonlinearBKNMorphism.Geometry.Correspondence.MonodromyEquivalence

/-!
# Parallel transport in the monodromy quotient

Local constancy in the fiber factor determines a unique horizontal lift
of each continuous path. This lift is the one given by the connection at
every differentiability point of the base path. Its endpoint records
composition with the path class. At the base point the resulting action
is the original monodromy representation.
-/

noncomputable section
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open Filter Set Topology CategoryTheory unitInterval
namespace NonlinearBKNMorphism.Graphs.Suspension

universe u v w
local instance trRealModel (Y : ComplexManifold.{u}) : NormedSpace ℝ Y.model :=
  NormedSpace.restrictScalars ℝ ℂ Y.model
local instance trRealTower (Y : ComplexManifold.{u}) : IsScalarTower ℝ ℂ Y.model :=
  IsScalarTower.restrictScalars ℝ ℂ Y.model

variable {K : KahlerBase.{u}}

namespace PathCover

/-- Adjoining the projection of a lifted path gives the class at its endpoint. -/
theorem append_projected {p q : PathCover K} (γ : Path p q) :
    append p (γ.map continuous_endpoint) = q := by
  obtain ⟨δ⟩ := origin_joined p
  have hd := projected_class δ
  have he : Path.Homotopic.Quotient.mk (δ.map continuous_endpoint) = path p :=
    point_injective (K := K) hd
  have ht := projected_class (δ.trans γ)
  rw [Path.map_trans] at ht
  let η : Path K.s₀.as (endpoint p) := δ.map continuous_endpoint
  change Path.Homotopic.Quotient.mk η = path p at he
  change point (K := K) (.mk (η.trans (γ.map continuous_endpoint))) = q at ht
  rw [Path.Homotopic.Quotient.mk_trans,he] at ht
  exact ht

variable (p : PathCover K) {z : K.S.carrier} (γ : Path (endpoint p) z)

def advance : C(I, PathCover K) :=
  (covering_endpoint K).liftPath γ p γ.source

theorem advance_source : advance p γ 0 = p :=
  (covering_endpoint K).liftPath_zero γ p γ.source

theorem advance_projects : endpoint ∘ advance p γ = γ :=
  (covering_endpoint K).liftPath_lifts γ p γ.source

theorem advance_target : advance p γ 1 = append p γ := by
  let q := advance p γ 1
  let δ : Path p q := ⟨advance p γ,advance_source p γ,rfl⟩
  have hq : endpoint q = z := (congrFun (advance_projects p γ) 1).trans γ.target
  have he : δ.map continuous_endpoint = γ.cast rfl hq := by
    ext t
    exact congrFun (advance_projects p γ) t
  have ht := append_projected δ
  rw [he] at ht
  have hcast {a b : K.S.carrier} (h : a = b) (η : Path (endpoint p) b) :
      append p (η.cast rfl h) = append p η := by subst a; rfl
  exact ht.symm.trans (hcast hq γ)

end PathCover

namespace CoverAtlas

variable {B : Type u} {R : Type v} {S : Type w}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace R] [ChartedSpace B R] [TopologicalSpace S] [ChartedSpace B S]
    (D : CoverAtlas K B R S) (L : ReductiveOfKahlerType K)
    {T : Type*} [TopologicalSpace T]

/-- A continuous lift whose fiber coordinates are locally constant
in the local product charts. -/
def ParallelAlong [D.ContinuousDeck] (g : T → S) (x : T → D.Space L) : Prop :=
  Continuous x ∧ ∀ t, ∃ p y, D.π p = g t ∧ D.point L p y = x t ∧
    x =ᶠ[𝓝 t] D.leaf L p y ∘ g

variable [D.ContinuousDeck]

theorem parallel_of_lift {g : T → S} {q : T → R} (hq : Continuous q)
    (he : D.π ∘ q = g) (y : L.Y.carrier) :
    D.ParallelAlong L g (fun t => D.point L (q t) y) := by
  subst g
  refine ⟨(D.point_continuous L).comp (hq.prodMk continuous_const),fun t =>
    ⟨q t,y,rfl,rfl,?_⟩⟩
  exact (hq.continuousAt.eventually (D.point_near L (q t))).mono fun _ h => h y

variable {D L} {g : T → S} {x x' : T → D.Space L}

theorem ParallelAlong.projects (h : D.ParallelAlong L g x) :
    D.project L ∘ x = g := by
  funext t
  obtain ⟨p,y,hp,hx,_⟩ := h.2 t
  rw [Function.comp_apply,← hx,D.project_point,hp]

theorem ParallelAlong.unique [T2Space S] [PreconnectedSpace T] (hg : Continuous g)
    (h : D.ParallelAlong L g x) (h' : D.ParallelAlong L g x') (t₀ : T) (he : x t₀ = x' t₀) :
    x = x' := by
  have ho : IsOpen {t | x t = x' t} := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨p,y,hp,hx,h₁⟩ := h.2 t
    obtain ⟨q,z,_,hx',h₂⟩ := h'.2 t
    have hh := D.leaf_unique L (hx.trans ((show x t = x' t from ht).trans hx'.symm))
    rw [hp] at hh
    exact h₁.trans ((hh.comp_tendsto (hg.tendsto t)).trans h₂.symm)
  have hc : IsClopen {t | x t = x' t} := ⟨isClosed_eq h.1 h'.1,ho⟩
  exact funext fun t => (show t ∈ {t | x t = x' t} by
    rw [hc.eq_univ ⟨t₀,he⟩]; exact mem_univ _)

variable [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℝ,B) ∞ S]
    [IsManifold 𝓘(ℝ,L.Y.model) ∞ L.Y.carrier]

/-- A path locally constant in the fiber charts solves the horizontal
differential equation at all differentiability points. -/
theorem ParallelAlong.horizontal {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [ChartedSpace H T] {t : T}
    (h : D.ParallelAlong L g x) (hg : MDifferentiableAt J 𝓘(ℝ,B) g t) :
    MDifferentiableAt J 𝓘(ℝ,B × L.Y.model) x t ∧
      ∀ v : E, mfderiv J 𝓘(ℝ,B × L.Y.model) x t v =
        D.horizontal L (x t) (mfderiv J 𝓘(ℝ,B) g t v) := by
  obtain ⟨p,y,hp,hx,he⟩ := h.2 t
  have hℓ := (D.leaf_smooth L p y).mdifferentiableAt (by simp)
  rw [hp] at hℓ
  refine ⟨(hℓ.comp t hg).congr_of_eventuallyEq he,fun v => ?_⟩
  rw [he.mfderiv_eq («I» := J) (I' := 𝓘(ℝ,B × L.Y.model)), mfderiv_comp t hℓ hg,← hx]
  have hd := D.horizontal_point L p y (show B from mfderiv J 𝓘(ℝ,B) g t v)
  rw [hp] at hd
  exact hd.symm

end CoverAtlas

namespace PathCover

variable (L : ReductiveOfKahlerType K) (p : PathCover K) {z : K.S.carrier}
    (γ : Path (endpoint p) z) (y : L.Y.carrier)

def travel (t : I) := (atlas K).point L (advance p γ t) y

theorem travel_parallel : (atlas K).ParallelAlong L γ (travel L p γ y) :=
  (atlas K).parallel_of_lift L (advance p γ).continuous (advance_projects p γ) y

theorem travel_source : travel L p γ y 0 = (atlas K).point L p y := by
  rw [travel,advance_source]

theorem travel_target : travel L p γ y 1 = (atlas K).point L (append p γ) y := by
  rw [travel,advance_target]

/-- Existence and uniqueness for a given continuous path and a starting
point in the quotient. -/
theorem travel_unique : ∃! x : I → (atlas K).Space L, (atlas K).ParallelAlong L γ x ∧
    x 0 = (atlas K).point L p y := by
  refine ⟨travel L p γ y,⟨travel_parallel L p γ y,travel_source L p γ y⟩,?_⟩
  rintro x ⟨h,h₀⟩
  exact h.unique γ.continuous (travel_parallel L p γ y) 0
    (h₀.trans (travel_source L p γ y).symm)

/-- The endpoint only depends on the relative homotopy class. -/
theorem travel_homotopic {η : Path (endpoint p) z} (h : γ.Homotopic η) :
    travel L p γ y 1 = travel L p η y 1 := by
  rw [travel_target,travel_target,append,append,Path.Homotopic.Quotient.eq.mpr h]

/-- Successive parallel transports compose in path order. -/
theorem travel_trans {w : K.S.carrier} (η : Path z w) :
    travel L p (γ.trans η) y 1 = travel L (append p γ) η y 1 := by
  rw [travel_target,append_trans]
  exact (travel_target L (append p γ) η y).symm

theorem travel_deck (a : K.PiOne) :
    travel L (a • p) γ (CoverAtlas.monodromy L a y) = travel L p γ y :=
  (travel_parallel L (a • p) γ _).unique γ.continuous (travel_parallel L p γ y) 0 (by
    exact (travel_source L (a • p) γ _).trans (((atlas K).point_orbit L a p y).trans
      (travel_source L p γ y).symm))

theorem loop_move (a : K.PiOne) (δ : Path K.s₀.as K.s₀.as)
    (h : Path.Homotopic.Quotient.mk δ = a.asIso.hom) :
    (atlas K).move a (append (origin K) δ) = origin K := by
  have he : (Path.Homotopic.Quotient.trans a.asIso.inv (.mk δ)) =
      Path.Homotopic.Quotient.refl K.s₀.as :=
    (congrArg (fun m : K.s₀ ⟶ K.s₀ => a.asIso.inv ≫ m) h).trans a.asIso.inv_hom_id
  change point (K := K) (Path.Homotopic.Quotient.trans a.asIso.inv
    ((Path.Homotopic.Quotient.refl _).trans (.mk δ))) = _
  rw [Path.Homotopic.Quotient.refl_trans,he]
  rfl

/-- Inverse precomposition in the deck action gives the original, covariant
monodromy on the fiber over the base point. -/
theorem travel_monodromy (a : K.PiOne) (δ : Path K.s₀.as K.s₀.as)
    (h : Path.Homotopic.Quotient.mk δ = a.asIso.hom) :
    travel L (origin K) δ y 1 = (atlas K).point L (origin K) (L.act (L.ρ a) y) := by
  have hh := (atlas K).point_orbit L a (append (origin K) δ) y
  rw [loop_move a δ h] at hh
  exact (travel_target L (origin K) δ y).trans hh.symm

end PathCover

namespace PathCover

variable (L : ReductiveOfKahlerType K)

/-- The lifting property for all starting points and all continuous paths,
without a choice of representative or an auxiliary completeness condition. -/
theorem exists_unique_parallel {s z : K.S.carrier} (γ : Path s z)
    (x₀ : (atlas K).Space L) (hx : (atlas K).project L x₀ = s) :
    ∃! x : I → (atlas K).Space L, (atlas K).ParallelAlong L γ x ∧ x 0 = x₀ := by
  subst s
  obtain ⟨p,y,rfl⟩ := (atlas K).onto L x₀
  exact travel_unique L p γ y

attribute [local instance] underlyingReal

variable [Nonempty L.Y.carrier]

theorem travel_horizontal {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [ChartedSpace H I] (p : PathCover K)
    {z : K.S.carrier} (γ : Path (endpoint p) z) (y : L.Y.carrier)
    {t : I} (h : MDifferentiableAt J 𝓘(ℝ,K.S.model) γ t) (v : E) :
    mfderiv J 𝓘(ℝ,K.S.model × L.Y.model) (travel L p γ y) t v =
      (realConnection L).lift (travel L p γ y t) (mfderiv J 𝓘(ℝ,K.S.model) γ t v) :=
  ((travel_parallel L p γ y).horizontal h).2 v

variable (M : ReductiveOfKahlerType K) [Nonempty M.Y.carrier]

/-- The correspondence of flat morphisms intertwines transport at every
time along a path. -/
theorem flatEquiv_travel (f : FlatMorphism L M) (p : PathCover K)
    {z : K.S.carrier} (γ : Path (endpoint p) z) (y : L.Y.carrier) (t : I) :
    (flatEquiv L M f).val.map (travel L p γ y t) = travel M p γ (f.ψ y) t :=
  flatEquiv_apply L M f (advance p γ t) y

end PathCover

end NonlinearBKNMorphism.Graphs.Suspension
