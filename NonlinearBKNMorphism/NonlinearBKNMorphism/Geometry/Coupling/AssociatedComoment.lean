import NonlinearBKNMorphism.Geometry.Coupling.NormalizedMoment
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Reduction of structure group and the associated comoment

We use left actions on principal spaces (the usual right action composed
with inversion). For a reduction from G to K, the diagonal quotients agree.
The resulting potential depends only on the field on the reference fiber,
and is smooth in each local choice of representatives.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Associated
open Filter
open scoped Manifold Topology ContDiff

variable {K G P Q Y S : Type*} [Group K] [Group G]
    [MulAction K P] [MulAction G Q] [MulAction K Y] [MulAction G Y]

abbrev Total (K P Y : Type*) [Group K] [MulAction K P] [MulAction K Y] :=
  Quotient (MulAction.orbitRel K (P × Y))

def point (K : Type*) [Group K] [MulAction K P] [MulAction K Y] (p : P) (y : Y) :
    Total K P Y := Quotient.mk _ (p,y)

theorem point_smul (k : K) (p : P) (y : Y) : point K (k • p) (k • y) = point K p y :=
  Quotient.sound (s := MulAction.orbitRel K (P × Y)) ⟨k,rfl⟩

/-- Principal torsor data of a reduction over S. -/
structure Reduction (K G P Q Y S : Type*) [Group K] [Group G]
    [MulAction K P] [MulAction G Q] [MulAction K Y] [MulAction G Y] where
  ι : K →* G
  embed : P → Q
  intertwine : ∀ k : K, ∀ p, embed (k • p) = ι k • embed p
  restricts : ∀ k : K, ∀ y : Y, ι k • y = k • y
  π : Q → S
  invariant : ∀ g : G, ∀ q, π (g • q) = π q
  cover : Function.Surjective (π ∘ embed)
  small : ∀ p p', π (embed p) = π (embed p') → ∃ k : K, k • p = p'
  large : ∀ q q', π q = π q' → ∃ g : G, g • q = q'
  free : ∀ q : Q, Function.Injective (fun g : G => g • q)

namespace Reduction
variable (R : Reduction K G P Q Y S)

def extend : Total K P Y → Total G Q Y :=
  Quotient.lift (fun a : P × Y => point G (R.embed a.1) a.2) (by
    rintro a ⟨p,y⟩ ⟨k,rfl⟩
    change point G (R.embed (k • p)) (k • y) = point G (R.embed p) y
    rw [R.intertwine, ← R.restricts, point_smul])

theorem injective : Function.Injective R.extend := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  rintro ⟨p,y⟩ ⟨q,z⟩ h
  have he : point G (R.embed p) y = point G (R.embed q) z := h
  obtain ⟨g,hg⟩ := Quotient.exact he
  have hq : g • R.embed q = R.embed p := congrArg Prod.fst hg
  have hz : g • z = y := congrArg Prod.snd hg
  obtain ⟨k,hk⟩ := R.small q p ((R.invariant g (R.embed q)).symm.trans (congrArg R.π hq))
  have eg : R.ι k = g := R.free (R.embed q)
    ((R.intertwine k q).symm.trans ((congrArg R.embed hk).trans hq.symm))
  subst g
  rw [R.restricts] at hz
  subst y
  subst p
  exact point_smul k q z

theorem surjective : Function.Surjective R.extend := by
  intro x
  refine Quotient.inductionOn x ?_
  rintro ⟨q,y⟩
  obtain ⟨p,hp⟩ := R.cover (R.π q)
  obtain ⟨g,hg⟩ := R.large (R.embed p) q hp
  refine ⟨point K p (g⁻¹ • y),?_⟩
  change point G (R.embed p) (g⁻¹ • y) = point G q y
  rw [← point_smul g (R.embed p) (g⁻¹ • y), hg, smul_inv_smul]

def equiv : Total K P Y ≃ Total G Q Y :=
  Equiv.ofBijective R.extend ⟨R.injective,R.surjective⟩

theorem equiv_point (p : P) (y : Y) :
    R.equiv (point K p y) = point G (R.embed p) y := rfl

end Reduction

variable {L E : Type*} [TopologicalSpace K]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [ChartedSpace L K]
    [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E Y]

/-- Equivariant lifts of sections of the real infinitesimal action. -/
def Lifts (K P L : Type*) [Group K] [MulAction K P] [TopologicalSpace K]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [ChartedSpace L K] :
    Submodule ℝ (P → L) where
  carrier := {ξ | ∀ k : K, ∀ p, ξ (k • p) = adjoint L k (ξ p)}
  add_mem' := by
    intro ξ η hξ hη k p
    simp only [Pi.add_apply, hξ k p, hη k p, map_add]
  zero_mem' := by intro k p; simp
  smul_mem' := by
    intro r ξ hξ k p
    simp only [Pi.smul_apply, hξ k p, map_smul]

namespace HamiltonianAction

variable (M : HamiltonianAction K L Y E)

/-- The comoment of Remark 4.3 on the diagonal quotient by K. -/
def reduced (ξ : Lifts K P L) : Total K P Y → ℝ :=
  Quotient.lift (fun a : P × Y => M.μ a.2 (ξ.val a.1)) (by
    rintro a ⟨p,y⟩ ⟨k,rfl⟩
    change M.μ (k • y) (ξ.val (k • p)) = M.μ y (ξ.val p)
    rw [ξ.property k p, M.equivariant])

def onTotal (R : Reduction K G P Q Y S) : Lifts K P L →ₗ[ℝ] (Total G Q Y → ℝ) where
  toFun ξ z := M.reduced ξ (R.equiv.symm z)
  map_add' ξ η := by
    funext z
    obtain ⟨q,rfl⟩ := R.equiv.surjective z
    simp only [Pi.add_apply, Equiv.symm_apply_apply]
    refine Quotient.inductionOn q ?_
    rintro ⟨p,y⟩
    exact map_add (M.μ y) (ξ.val p) (η.val p)
  map_smul' r ξ := by
    funext z
    obtain ⟨q,rfl⟩ := R.equiv.surjective z
    simp only [Pi.smul_apply, Equiv.symm_apply_apply, RingHom.id_apply]
    refine Quotient.inductionOn q ?_
    rintro ⟨p,y⟩
    exact map_smul (M.μ y) r (ξ.val p)

variable (R : Reduction K G P Q Y S)

theorem onTotal_apply (ξ : Lifts K P L) (p : P) (y : Y) :
    M.onTotal R ξ (point G (R.embed p) y) = M.μ y (ξ.val p) := by
  change M.reduced ξ (R.equiv.symm (R.equiv (point K p y))) = _
  rw [Equiv.symm_apply_apply]
  rfl

def fields (K P L Y E : Type*) [Group K] [TopologicalSpace K] [MulAction K P] [MulAction K Y]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [ChartedSpace L K]
    [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E Y] :
    Lifts K P L →ₗ[ℝ] (P → Y → E) where
  toFun ξ p := action K L Y E (ξ.val p)
  map_add' ξ η := funext fun p => map_add (action K L Y E) (ξ.val p) (η.val p)
  map_smul' r ξ := funext fun p => map_smul (action K L Y E) r (ξ.val p)

/-- The resulting scalar is smooth in any smooth realization of the
G-quotient admitting local representatives from the reduction. -/
theorem smooth_onTotal {D U A : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace U] [ChartedSpace D U]
    [TopologicalSpace P] [ChartedSpace A P] (ξ : Lifts K P L)
    (hs : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,L) ∞ ξ.val)
    (q : U → Total G Q Y)
    (rep : ∀ x, ∃ (r : U → P) (y : U → Y),
      ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,A) ∞ r x ∧ ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ y x ∧
        ∀ᶠ z in 𝓝 x, q z = point G (R.embed (r z)) (y z)) :
    ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,ℝ) ∞ (M.onTotal R ξ ∘ q) := by
  intro x
  obtain ⟨r,y,hr,hy,he⟩ := rep x
  apply (((M.smooth _).comp x hy).clm_apply ((hs _).comp x hr)).congr_of_eventuallyEq
  filter_upwards [he] with z hz
  simp only [Function.comp_apply, hz, M.onTotal_apply]

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [ContinuousSMul K Y] [FiniteDimensional ℝ L] [IsManifold 𝓘(ℝ,E) 1 Y]
    (o : Y)

/-- Dependence on the infinitesimal field alone. This works for
non-effective actions as well. -/
theorem lift_independent (ξ η : Lifts K P L) (h : fields K P L Y E ξ = fields K P L Y E η) :
    (M.normalized o).onTotal R ξ = (M.normalized o).onTotal R η := by
  funext z
  obtain ⟨w,rfl⟩ := R.equiv.surjective z
  refine Quotient.inductionOn w ?_
  rintro ⟨p,y⟩
  have hq : (action K L Y E).rangeRestrict (ξ.val p) =
      (action K L Y E).rangeRestrict (η.val p) := Subtype.ext (congrFun h p)
  change (M.normalized o).onTotal R ξ (R.equiv (point K p y)) =
    (M.normalized o).onTotal R η (R.equiv (point K p y))
  rw [R.equiv_point, onTotal_apply, onTotal_apply, ← M.effective_apply, ← M.effective_apply, hq]

private theorem field_surjective {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (t : A →ₗ[ℝ] B) : Function.Surjective t.rangeRestrict := by
  rintro ⟨_,x,rfl⟩
  exact ⟨x,rfl⟩

private theorem ker_fields :
    LinearMap.ker (fields K P L Y E).rangeRestrict ≤
      LinearMap.ker ((M.normalized o).onTotal R) := by
  intro ξ h
  have he : (fields K P L Y E).rangeRestrict ξ = 0 := LinearMap.mem_ker.mp h
  have h₀ : fields K P L Y E ξ = fields K P L Y E 0 :=
    (congrArg Subtype.val he).trans (map_zero _).symm
  exact LinearMap.mem_ker.mpr ((M.lift_independent R o ξ 0 h₀).trans (map_zero _))

/-- A linear comoment on the image in actual fields. Its values are
functions on the diagonal quotient by the full structure group. -/
def comoment : LinearMap.range (fields K P L Y E) →ₗ[ℝ] (Total G Q Y → ℝ) :=
  LinearMap.liftOfSurjective (field_surjective (fields K P L Y E))
    ⟨(M.normalized o).onTotal R,M.ker_fields R o⟩

theorem comoment_lift (ξ : Lifts K P L) :
    M.comoment R o ((fields K P L Y E).rangeRestrict ξ) = (M.normalized o).onTotal R ξ :=
  LinearMap.congr_fun (congrArg Subtype.val
    ((LinearMap.liftOfSurjective (field_surjective (fields K P L Y E))).symm_apply_apply
      ⟨(M.normalized o).onTotal R,M.ker_fields R o⟩)) ξ

theorem comoment_apply (ξ : Lifts K P L) (p : P) (y : Y) :
    M.comoment R o ((fields K P L Y E).rangeRestrict ξ) (point G (R.embed p) y) =
      (M.normalized o).μ y (ξ.val p) := by
  rw [M.comoment_lift, onTotal_apply]

end HamiltonianAction
end NonlinearBKNMorphism.Coupling.Associated
