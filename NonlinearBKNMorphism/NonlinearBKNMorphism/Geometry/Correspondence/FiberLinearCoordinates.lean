import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
Transport of smooth vertical complex structures under separate linear
changes of base and fiber coordinates. The conjugation carries the
vertical Nijenhuis tensor to the original tensor in the new basis.
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace NonlinearBKNMorphism.FiberNewlander

set_option maxHeartbeats 1500000

variable {B V B' V' : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup B'] [NormedSpace ℝ B']
    [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- Vertical Nijenhuis tensor on constant vertical directions. -/
def verticalNijenhuis (J : B × V → V →L[ℝ] V) (x : B × V) (v w : V) : V :=
  let D := fderiv ℝ J x
  D (0,J x v) w - D (0,J x w) v + J x (D (0,w) v - D (0,v) w)

section Real

variable (b : B ≃L[ℝ] B') (r : V ≃L[ℝ] V') (J : B × V → V →L[ℝ] V)

/-- A fixed change of linear coordinates in both variables. -/
def conjugate (y : B' × V') : V' →L[ℝ] V' :=
  (r.arrowCongr r) (J ((b.prodCongr r).symm y))

theorem conjugate_at (x : B × V) (v : V) :
    conjugate b r J (b.prodCongr r x) (r v) = r (J x v) := by
  unfold conjugate
  rw [ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.symm_apply_apply]

theorem conjugate_smooth {x : B × V} (hx : ContDiffAt ℝ ∞ J x) :
    ContDiffAt ℝ ∞ (conjugate b r J) (b.prodCongr r x) := by
  have h : ContDiffAt ℝ ∞ J ((b.prodCongr r).symm (b.prodCongr r x)) := by simpa using hx
  exact (r.arrowCongr r).contDiff.contDiffAt.comp _
    (h.comp _ (b.prodCongr r).symm.contDiff.contDiffAt)

theorem conjugate_derivative {x : B × V} (hx : DifferentiableAt ℝ J x) (v w : V) :
    fderiv ℝ (conjugate b r J) (b.prodCongr r x) (0,r v) (r w) =
      r (fderiv ℝ J x (0,v) w) := by
  let T := b.prodCongr r
  have h : DifferentiableAt ℝ J (T.symm (T x)) := by rwa [T.symm_apply_apply]
  have e := (r.arrowCongr r).hasFDerivAt.comp (T x)
    (h.hasFDerivAt.comp (T x) T.symm.hasFDerivAt)
  change fderiv ℝ ((r.arrowCongr r) ∘ J ∘ T.symm) (T x) (0,r v) (r w) = _
  rw [e.fderiv]
  change r (fderiv ℝ J (T.symm (T x)) (b.symm 0, r.symm (r v)) (r.symm (r w))) = _
  rw [T.symm_apply_apply, map_zero, r.symm_apply_apply, r.symm_apply_apply]

theorem conjugate_nijenhuis {x : B × V} (hx : DifferentiableAt ℝ J x) (v w : V) :
    verticalNijenhuis (conjugate b r J) (b.prodCongr r x) (r v) (r w) =
      r (verticalNijenhuis J x v w) := by
  unfold verticalNijenhuis
  dsimp only
  rw [conjugate_at, conjugate_at, conjugate_derivative b r J hx,
    conjugate_derivative b r J hx,conjugate_derivative b r J hx,conjugate_derivative b r J hx,
    ← map_sub, ← map_sub, conjugate_at, map_add]

end Real

variable [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [NormedSpace ℂ V'] [IsScalarTower ℝ ℂ V']

/-- The coordinate conclusion on a fixed pair of model spaces. -/
def Solvable (B V : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] : Prop :=
  ∀ {U : Set (B × V)} {J : B × V → V →L[ℝ] V} {p : B × V},
    IsOpen U → p ∈ U → ContDiffOn ℝ ∞ J U →
    (∀ q ∈ U, ∀ v, J q (J q v) = -v) →
    (∀ q ∈ U, ∀ v w, verticalNijenhuis J q v w = 0) →
    ∃ e : OpenPartialHomeomorph (B × V) (B × V), p ∈ e.source ∧
      e.source ⊆ U ∧ ∀ x ∈ e.source, (e x).1 = x.1 ∧ ContDiffAt ℝ ∞ e x ∧
        ContDiffAt ℝ ∞ e.symm (e x) ∧ ∀ w : V,
        fderiv ℝ e x (0,J x w) = (0,Complex.I • (fderiv ℝ e x (0,w)).2)

/-- Restriction of a complex equivalence between possibly different model spaces. -/
def realEquiv (a : V ≃L[ℂ] V') : V ≃L[ℝ] V' where
  toLinearEquiv := a.toLinearEquiv.restrictScalars ℝ
  continuous_toFun := a.continuous
  continuous_invFun := a.symm.continuous

/-- Transfer a coordinate theorem to different real base and complex fiber
models. Neither change has to preserve the norm. -/
theorem transfer (b : B ≃L[ℝ] B') (a : V ≃L[ℂ] V') (h : Solvable B' V') :
    Solvable B V := by
  intro U J p ho hp hJ hs hn
  let r := realEquiv a
  let T := b.prodCongr r
  let W := T.symm ⁻¹' U
  have hw : IsOpen W := ho.preimage T.symm.continuous
  have hw' (x : B × V) : T x ∈ W ↔ x ∈ U := by
    change T.symm (T x) ∈ U ↔ _
    rw [T.symm_apply_apply]
  have hj : ContDiffOn ℝ ∞ (conjugate b r J) W := by
    intro y hy
    obtain ⟨x,rfl⟩ := T.surjective y
    exact (conjugate_smooth b r J (hJ.contDiffAt (ho.mem_nhds ((hw' x).mp hy)))).contDiffWithinAt
  have hs' : ∀ y ∈ W, ∀ v, conjugate b r J y (conjugate b r J y v) = -v := by
    intro y hy v
    obtain ⟨x,rfl⟩ := T.surjective y
    obtain ⟨w,rfl⟩ := r.surjective v
    rw [conjugate_at,conjugate_at,hs x ((hw' x).mp hy),map_neg]
  have hn' : ∀ y ∈ W, ∀ v w, verticalNijenhuis (conjugate b r J) y v w = 0 := by
    intro y hy v w
    obtain ⟨x,rfl⟩ := T.surjective y
    obtain ⟨v,rfl⟩ := r.surjective v
    obtain ⟨w,rfl⟩ := r.surjective w
    have hx := (hw' x).mp hy
    rw [conjugate_nijenhuis b r J ((hJ.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)),
      hn x hx,map_zero]
  obtain ⟨e,he,hu,hc⟩ := h hw ((hw' p).mpr hp) hj hs' hn'
  let g := (T.toHomeomorph.transOpenPartialHomeomorph e).transHomeomorph T.symm.toHomeomorph
  refine ⟨g,he,fun x hx => (hw' x).mp (hu hx),?_⟩
  intro x hx
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hc (T x) hx
  have h₅ : ContDiffAt ℝ ∞ e.symm (T (g x)) := by
    change ContDiffAt ℝ ∞ e.symm (T (T.symm (e (T x))))
    rwa [T.apply_symm_apply]
  refine ⟨?_,T.symm.contDiff.contDiffAt.comp x (h₂.comp x T.contDiff.contDiffAt),
    T.symm.contDiff.contDiffAt.comp _ (h₅.comp _ T.contDiff.contDiffAt),?_⟩
  · change b.symm (e (T x)).1 = x.1
    rw [h₁]
    exact b.symm_apply_apply _
  intro w
  have dg : HasFDerivAt g
      (T.symm.toContinuousLinearMap.comp
        ((fderiv ℝ e (T x)).comp T.toContinuousLinearMap)) x :=
    T.symm.hasFDerivAt.comp x
      ((h₂.differentiableAt (by simp)).hasFDerivAt.comp x T.hasFDerivAt)
  have dv (v : V) : fderiv ℝ g x (0,v) = T.symm (fderiv ℝ e (T x) (0,r v)) := by
    rw [dg.fderiv]
    change T.symm (fderiv ℝ e (T x) (b 0,r v)) = _
    rw [map_zero]
  have de := h₄ (r w)
  rw [conjugate_at] at de
  rw [dv,dv,de]
  exact Prod.ext b.symm.map_zero (a.symm.map_smul Complex.I _)

/-- Passing to coordinates in finite complex bases lowers both model
universes to the universe of finite tuples of complex numbers. -/
theorem of_euclidean [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
    [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    (h : ∀ n m : ℕ, Solvable (Fin n → ℂ) (Fin m → ℂ)) : Solvable B V :=
  transfer (realEquiv (Module.finBasis ℂ B).equivFun.toContinuousLinearEquiv)
    (Module.finBasis ℂ V).equivFun.toContinuousLinearEquiv (h _ _)

end NonlinearBKNMorphism.FiberNewlander
