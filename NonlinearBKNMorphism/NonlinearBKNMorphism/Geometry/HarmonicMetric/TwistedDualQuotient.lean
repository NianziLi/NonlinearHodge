import NonlinearBKNMorphism.Geometry.HarmonicMetric.TwistedDualRelation

/-!
# The quotient description of the polarization

At any point, a vector of the Čech line is a compatible collection of
one scalar per frame containing the point. Taking the quotient of the
homogeneous data by the theta and scaling relation gives exactly these
collections. The comparison is linear on every space of representatives.
-/

noncomputable section
open Set Filter Topology Complex
open scoped Manifold ContDiff

namespace NonlinearBKNMorphism.Polarized.Jumping.Twisted.Dual
open Examples

set_option maxHeartbeats 750000

abbrev Frame (u : ℂ) (y : Twisted u) :=
  {p : Bool × ℂ // y ∈ (polarization u).U p}

/-- The fibre defined by the transition functions of the given atlas. -/
def compatible (u : ℂ) (y : Twisted u) : Submodule ℂ (Frame u y → ℂ) where
  carrier := {f | ∀ p q, f q = (polarization u).τ p.val q.val y * f p}
  zero_mem' := fun _ _ => (mul_zero _).symm
  add_mem' := by
    intro f g hf hg p q
    rw [Pi.add_apply,Pi.add_apply,hf p q,hg p q,mul_add]
  smul_mem' := by
    intro c f hf p q
    rw [Pi.smul_apply,Pi.smul_apply,hf p q,smul_eq_mul,smul_eq_mul,mul_left_comm]

/-- A homogeneous representative, including the value on the line vector. -/
structure Lift (u : ℂ) (y : Twisted u) where
  z : ℂ
  v : V₀
  ne : v ≠ 0
  base_eq : point u z v = y
  l : ℂ

variable (u : ℂ) (y : Twisted u)

/-- Linear coordinates of the dual vector in every frame at y. -/
def evaluate (z : ℂ) (v : V₀) (hv : v ≠ 0) (h : point u z v = y) :
    ℂ →ₗ[ℂ] compatible u y where
  toFun l := ⟨fun p => coeff u p.val z v * l,by
    intro p q
    have hp : point u z v ∈ (polarization u).U p.val := h.symm ▸ p.property
    have hq : point u z v ∈ (polarization u).U q.val := h.symm ▸ q.property
    have he := coeff_change u p.val q.val z v hv hp hq
    rw [h] at he
    simp only [he,mul_assoc]⟩
  map_add' a b := Subtype.ext (funext fun _ => mul_add _ a b)
  map_smul' c l := Subtype.ext (funext fun p => mul_left_comm (coeff u p.val z v) c l)

theorem evaluate_bijective (z : ℂ) (v : V₀) (hv : v ≠ 0) (h : point u z v = y) :
    Function.Bijective (evaluate u y z v hv h) := by
  obtain ⟨p,hp⟩ := (polarization u).cover y
  let i : Frame u y := ⟨p,hp⟩
  have hp' : point u z v ∈ (polarization u).U p := h.symm ▸ hp
  constructor
  · intro a b he
    exact mul_left_cancel₀ (coeff_ne u p z v hv hp')
      (congrArg (fun f : compatible u y => f.val i) he)
  · intro f
    let l := f.val i / coeff u p z v
    refine ⟨l,Subtype.ext (funext fun j => ?_)⟩
    have hi : (evaluate u y z v hv h l).val i = f.val i :=
      mul_div_cancel₀ _ (coeff_ne u p z v hv hp')
    rw [(evaluate u y z v hv h l).property i j,hi]
    exact (f.property i j).symm

def evaluateEquiv (z : ℂ) (v : V₀) (hv : v ≠ 0) (h : point u z v = y) :
    ℂ ≃ₗ[ℂ] compatible u y :=
  LinearEquiv.ofBijective _ (evaluate_bijective u y z v hv h)

def coordinates (a : Lift u y) : compatible u y :=
  evaluate u y a.z a.v a.ne a.base_eq a.l

theorem coordinates_apply (a : Lift u y) (p : Frame u y) :
    (coordinates u y a).val p = coeff u p.val a.z a.v * a.l := rfl

theorem coordinates_eq_iff (a b : Lift u y) :
    coordinates u y a = coordinates u y b ↔ Related u a.z a.v a.l b.z b.v b.l := by
  have he := a.base_eq.trans b.base_eq.symm
  constructor
  · intro h
    obtain ⟨p,hp⟩ := (polarization u).cover y
    have hp' : point u a.z a.v ∈ (polarization u).U p := a.base_eq.symm ▸ hp
    exact (related_iff u a.ne b.ne hp').mpr
      ⟨he,congrArg (fun f : compatible u y => f.val ⟨p,hp⟩) h⟩
  · intro h
    apply Subtype.ext
    funext p
    have hp : point u a.z a.v ∈ (polarization u).U p.val := a.base_eq.symm ▸ p.property
    exact ((related_iff u a.ne b.ne hp).mp h).2

/-- The relation on homogeneous representatives restricted to a fibre. -/
def orbit : Setoid (Lift u y) where
  r a b := Related u a.z a.v a.l b.z b.v b.l
  iseqv :=
    { refl := fun a => (coordinates_eq_iff u y a a).mp rfl
      symm := fun {a b} h =>
        (coordinates_eq_iff u y b a).mp ((coordinates_eq_iff u y a b).mpr h).symm
      trans := fun {a b c} h k => (coordinates_eq_iff u y a c).mp
        (((coordinates_eq_iff u y a b).mpr h).trans ((coordinates_eq_iff u y b c).mpr k)) }

def quotientMap : Quotient (orbit u y) → compatible u y :=
  Quotient.lift (coordinates u y) fun a b h => (coordinates_eq_iff u y a b).mpr h

theorem quotientMap_bijective : Function.Bijective (quotientMap u y) := by
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x x' h
    exact Quotient.sound ((coordinates_eq_iff u y x x').mp h)
  · intro f
    obtain ⟨z,a,b,hv,he⟩ := cover u y
    have hn : ((a,b) : V₀) ≠ 0 := by
      intro h
      rcases hv with ha | hb
      · exact ha (congrArg Prod.fst h)
      · exact hb (congrArg Prod.snd h)
    obtain ⟨l,hl⟩ := (evaluate_bijective u y z (a,b) hn he).2 f
    exact ⟨Quotient.mk _ ⟨z,(a,b),hn,he,l⟩,hl⟩

def quotientEquiv : Quotient (orbit u y) ≃ compatible u y :=
  Equiv.ofBijective _ (quotientMap_bijective u y)

theorem quotientEquiv_apply (a : Lift u y) (p : Frame u y) :
    (quotientEquiv u y (Quotient.mk _ a)).val p = coeff u p.val a.z a.v * a.l := rfl

end NonlinearBKNMorphism.Polarized.Jumping.Twisted.Dual

