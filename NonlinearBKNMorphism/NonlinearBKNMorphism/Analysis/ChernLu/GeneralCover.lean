import NonlinearBKNMorphism.Geometry.Correspondence.MonodromyConnection

/-!
# Covering charts for a pointed connected complex manifold

Only the pointed topological base is used to label the sheets. In particular
no metric or compactness assumption enters the construction of the quotient.
-/

noncomputable section
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open scoped Manifold ContDiff Topology
open Filter Set

namespace NonlinearBKNMorphism.ChernLu.Normal.General

universe u v w

/-- The data needed to form a based monodromy representation. -/
structure PointedBase where
  S : ComplexManifold.{u}
  s₀ : FundamentalGroupoid S.carrier
  connected : ConnectedSpace S.carrier

namespace PointedBase

open CategoryTheory

/-- The group of based homotopy classes of loops. -/
abbrev PiOne (B : PointedBase.{u}) := Aut B.s₀

/-- The path-class model of the universal cover with variable endpoint. -/
abbrev Cover (B : PointedBase.{u}) :=
  Σ s : FundamentalGroupoid B.S.carrier, (B.s₀ ⟶ s)

/-- Inverse precomposition gives the left deck action with the categorical
automorphism multiplication convention. -/
def deck (B : PointedBase.{u}) (γ : B.PiOne) (p : B.Cover) : B.Cover := by
  obtain ⟨_, invPath, _, _⟩ := γ
  exact ⟨p.1, invPath ≫ p.2⟩

end PointedBase

/-- Forget the extra hypotheses of the compact Kähler application. -/
def ofKahlerBase (K : KahlerBase.{u}) : PointedBase.{u} := ⟨K.S,K.s₀,K.connected⟩

variable {K : PointedBase.{u}} {B : Type u} {R : Type v} {S : Type w}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace R] [ChartedSpace B R] [TopologicalSpace S] [ChartedSpace B S]

/-- A smooth realization of the cover of path classes. Germs of local
sections suffice. The model space is the one used on the base. -/
structure CoverAtlas (K : PointedBase.{u}) (B R S : Type*)
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace R] [ChartedSpace B R]
    [TopologicalSpace S] [ChartedSpace B S] where
  label : R ≃ K.Cover
  base : K.S.carrier ≃ S
  branch : R → S → R
  center : ∀ p, branch p (base (label p).1.as) = p
  right : ∀ p, ∀ᶠ s in 𝓝 (base (label p).1.as), base (label (branch p s)).1.as = s
  left : ∀ p, ∀ᶠ q in 𝓝 p, branch p (base (label q).1.as) = q
  smooth : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (fun p => base (label p).1.as)
  local_smooth : ∀ p, ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ (branch p) (base (label p).1.as)

namespace CoverAtlas

variable (D : CoverAtlas K B R S)
def π (p : R) := D.base (D.label p).1.as

open CategoryTheory in
theorem transitive {p q : K.Cover} (h : p.1.as = q.1.as) :
    ∃ γ : K.PiOne, K.deck γ p = q := by
  rcases p with ⟨⟨a⟩,p⟩
  rcases q with ⟨⟨b⟩,q⟩
  change a = b at h
  subst b
  refine ⟨⟨p ≫ inv q, q ≫ inv p, by simp, by simp⟩, ?_⟩
  change (Sigma.mk _ ((q ≫ inv p) ≫ p) : K.Cover) = _
  simp

def move (γ : K.PiOne) (p : R) := D.label.symm (K.deck γ (D.label p))

class ContinuousDeck (D : CoverAtlas K B R S) : Prop where
  continuous : ∀ γ : K.PiOne, Continuous (D.move γ)


@[simp] theorem π_move (γ : K.PiOne) (p : R) : D.π (D.move γ p) = D.π p := by
  simp only [π,move,Equiv.apply_symm_apply]
  rfl

def sheet (p : R) := interior {s | D.π (D.branch p s) = s ∧ ContinuousAt (D.branch p) s}

theorem sheet_open (p : R) : IsOpen (D.sheet p) := isOpen_interior

theorem sheet_center (p : R) : D.π p ∈ D.sheet p := by
  apply mem_interior_iff_mem_nhds.mpr
  obtain ⟨U,hU,hopen,hu⟩ := mem_nhds_iff.mp (D.left p)
  have ht : Tendsto (D.branch p) (𝓝 (D.π p)) (𝓝 p) := by
    have he : D.branch p (D.π p) = p := D.center p
    simpa only [he] using (show Tendsto (D.branch p) (𝓝 (D.π p)) (𝓝 (D.branch p (D.π p)))
      from (D.local_smooth p).continuousAt)
  filter_upwards [D.right p,ht.eventually (hopen.eventually_mem hu)] with s hs hs'
  have he : D.π (D.branch p s) = s := hs
  have hv := (D.local_smooth (D.branch p s)).continuousAt
  have hr := D.right (D.branch p s)
  change ContinuousAt _ (D.π (D.branch p s)) at hv
  change ∀ᶠ t in 𝓝 (D.π (D.branch p s)), D.π (D.branch (D.branch p s) t) = t at hr
  rw [he] at hv hr
  have h₁ : D.branch (D.branch p s) s = D.branch p s := by
    simpa only [he] using (show D.branch (D.branch p s) (D.π (D.branch p s)) = _ from D.center _)
  refine ⟨hs,hv.congr_of_eventuallyEq ?_⟩
  filter_upwards [hr,hv.eventually (hopen.eventually_mem (h₁.symm ▸ hs'))] with t ht₁ ht₂
  exact (congrArg (D.branch p) ht₁.symm).trans (hU ht₂)

theorem sheet_proj {s : S} {p : R} (h : s ∈ D.sheet p) :
    D.π (D.branch p s) = s := (interior_subset h).1

theorem sheet_continuous {s : S} {p : R} (h : s ∈ D.sheet p) :
    ContinuousAt (D.branch p) s := (interior_subset h).2

theorem compare [D.ContinuousDeck] {s : S} {p q : R}
    (hp : s ∈ D.sheet p) (hq : s ∈ D.sheet q) :
    ∃ γ : K.PiOne, D.move γ ∘ D.branch p =ᶠ[𝓝 s] D.branch q := by
  have he := (D.sheet_proj hp).trans (D.sheet_proj hq).symm
  obtain ⟨γ,hγ⟩ := transitive (D.base.injective he)
  have ha : D.move γ (D.branch p s) = D.branch q s := by simp [move,hγ]
  have ht : Tendsto (D.move γ ∘ D.branch p) (𝓝 s) (𝓝 (D.branch q s)) := by
    rw [← ha]
    exact (ContinuousDeck.continuous γ).continuousAt.comp (D.sheet_continuous hp)
  have hb : Tendsto (D.branch q) (𝓝 s) (𝓝 (D.branch q s)) := D.sheet_continuous hq
  refine ⟨γ,?_⟩
  filter_upwards [ht.eventually (D.left _),hb.eventually (D.left _),
    (D.sheet_open p).eventually_mem hp,(D.sheet_open q).eventually_mem hq] with t ht₁ ht₂ hp' hq'
  have he' : D.π ((D.move γ ∘ D.branch p) t) = D.π (D.branch q t) := by
    rw [Function.comp_apply, D.π_move, D.sheet_proj hp', D.sheet_proj hq']
  exact ht₁.symm.trans ((congrArg (D.branch (D.branch q s)) he').trans ht₂)


open CategoryTheory

theorem deck_mul (γ δ : K.PiOne) (p : K.Cover) :
    K.deck (γ * δ) p = K.deck γ (K.deck δ p) := by
  have h := Category.assoc γ.asIso.inv δ.asIso.inv p.2
  exact congrArg (fun t => (Sigma.mk p.1 t : K.Cover)) h

theorem deck_one (p : K.Cover) : K.deck 1 p = p := by
  change (Sigma.mk p.1 (𝟙 _ ≫ p.2) : K.Cover) = p
  simp

theorem free (γ : K.PiOne) (p : K.Cover) (he : K.deck γ p = p) : γ = 1 := by
  have h₁ : γ.asIso.inv ≫ p.2 = p.2 := sigma_mk_injective he
  have h₂ : γ.asIso.inv = 𝟙 _ := (cancel_mono p.2).mp (by rw [h₁,Category.id_comp])
  apply Aut.ext
  apply Iso.ext
  change γ.asIso.hom = 𝟙 _
  have h₃ := γ.asIso.hom_inv_id
  rw [h₂,Category.comp_id] at h₃
  exact h₃

end CoverAtlas

/-- A cover already used for compact monodromy has the same path labels. -/
def ofCoverAtlas {K : KahlerBase.{u}} (D : Graphs.Suspension.CoverAtlas K B R S) :
    CoverAtlas (ofKahlerBase K) B R S :=
  ⟨D.label,D.base,D.branch,D.center,D.right,D.left,D.smooth,D.local_smooth⟩

instance {K : KahlerBase.{u}} (D : Graphs.Suspension.CoverAtlas K B R S) [D.ContinuousDeck] :
    (ofCoverAtlas D).ContinuousDeck :=
  ⟨fun γ => Graphs.Suspension.CoverAtlas.ContinuousDeck.continuous (D := D) γ⟩

end NonlinearBKNMorphism.ChernLu.Normal.General
