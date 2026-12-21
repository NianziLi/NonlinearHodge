import NonlinearBKNMorphism.Geometry.FlatBundles.AdmissibleFlatMorphism
import NonlinearBKNMorphism.Examples.EllipticSections.TranslationCentralizer

/-!
# Affine actions of reductive presentations with line fiber

Use an arbitrary biholomorphic identification of the reference fiber
with the complex line. Joint holomorphy in Definition 5.20 is tested on
one-parameter subgroups to obtain entire orbit maps.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.EllipticSections.AffineRadical

open NzLean.NonlinearHarmonicMetrics.Definition520
open NonlinearHodge.PaperGeometry Set
open scoped Manifold

universe u

variable {B : KahlerBase.{u}} (L : ReductiveOfKahlerType B)

private theorem act_mul (g h : L.G.Points) :
    L.act (g*h) = L.act g ∘ L.act h := by
  unfold ReductiveOfKahlerType.act
  rw [map_mul]
  rfl

private theorem act_one : L.act 1 = id := by
  unfold ReductiveOfKahlerType.act
  rw [map_one]
  rfl

private theorem act_hol (g : L.G.Points) :
    MDifferentiable 𝓘(ℂ,L.Y.model) 𝓘(ℂ,L.Y.model) (L.act g) :=
  (show ComplexManifold.HolomorphicMap L.Y L.Y from (L.action g).asIso.hom).holomorphic

abbrev stabilizer (ω : SuspendedMetric.Tensor L.Y) : Set L.G.Points :=
  metricStabilizer L.G L.Y L.action ω

theorem stabilizer_mul (ω : SuspendedMetric.Tensor L.Y)
    {g h : L.G.Points} (hg : g ∈ stabilizer L ω) (hh : h ∈ stabilizer L ω) :
    g*h ∈ stabilizer L ω := by
  intro y v w
  change ω.eval (L.act (g*h) y, SuspendedMetric.jac L.Y (L.act (g*h)) y v,
      SuspendedMetric.jac L.Y (L.act (g*h)) y w) = _
  rw [act_mul, SuspendedMetric.jac_comp _ y (act_hol L g _) (act_hol L h _)]
  exact (hg _ _ _).trans (hh y v w)

theorem stabilizer_pow (ω : SuspendedMetric.Tensor L.Y)
    (g : L.G.Points) (hg : g ∈ stabilizer L ω) (m : ℕ) :
    g ^ m ∈ stabilizer L ω := by
  induction m with
  | zero =>
    rw [pow_zero]
    intro y v w
    change ω.eval (L.act 1 y, SuspendedMetric.jac L.Y (L.act 1) y v,
        SuspendedMetric.jac L.Y (L.act 1) y w) = _
    rw [act_one,SuspendedMetric.jac_id]
    rfl
  | succ m ih =>
    rw [pow_succ]
    exact stabilizer_mul L ω ih hg

structure LineChart (Y : ComplexManifold.{u}) where
  e : Y.carrier ≃ ℂ
  hol : MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,ℂ) e
  invhol : MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,Y.model) e.symm

variable (c : LineChart L.Y)

def affineAction (g : L.G.Points) (z : ℂ) := c.e (L.act g (c.e.symm z))

theorem action_one (z : ℂ) : affineAction L c 1 z = z := by
  simp only [affineAction,act_one,id_eq,Equiv.apply_symm_apply]

theorem action_mul (g h : L.G.Points) (z : ℂ) :
    affineAction L c (g*h) z = affineAction L c g (affineAction L c h z) := by
  simp only [affineAction,act_mul,Function.comp_apply,Equiv.symm_apply_apply]

theorem action_ext {g h : L.G.Points}
    (he : ∀ z, affineAction L c g z = affineAction L c h z) : g = h := by
  apply L.faithful
  apply CategoryTheory.Aut.ext
  apply CategoryTheory.Iso.ext
  apply ComplexManifold.HolomorphicMap.ext
  intro y
  have e := c.e.injective (he (c.e y))
  rw [Equiv.symm_apply_apply] at e
  exact e

theorem action_hol (g : L.G.Points) :
    Differentiable ℂ (affineAction L c g) := by
  exact mdifferentiable_iff_differentiable.mp
    (c.hol.comp ((act_hol L g).comp c.invhol))

theorem parameter_hol (f : ℂ → L.G.Points)
    (hf : Differentiable ℂ (L.G.coord ∘ f)) (w : ℂ) :
    Differentiable ℂ (fun z => affineAction L c (f z) w) := by
  let p := fun x : Fin 1 → ℂ => x 0
  let i := fun z : ℂ => fun _ : Fin 1 => z
  have hp : Differentiable ℂ p := differentiable_apply _
  have hi : Differentiable ℂ i := differentiable_pi.mpr fun _ => differentiable_id
  have h := L.holomorphic 1 univ isOpen_univ (f ∘ p)
    (fun _ => c.e.symm w) (hf.comp hp).differentiableOn mdifferentiable_const.mdifferentiableOn
  exact (mdifferentiable_iff_differentiable.mp
    (c.hol.comp (mdifferentiableOn_univ.mp h))).comp hi

def slope (g : L.G.Points) := affineAction L c g 1 - affineAction L c g 0

theorem affine_data (g : L.G.Points) :
    slope L c g ≠ 0 ∧ ∀ z, affineAction L c g z =
      slope L c g * z + affineAction L c g 0 := by
  obtain ⟨a,b,ha,he⟩ := affine_of_entire_inverse
    (action_hol L c g) (action_hol L c g⁻¹)
    (fun z => by rw [← action_mul, inv_mul_cancel, action_one])
    (fun z => by rw [← action_mul, mul_inv_cancel, action_one])
  have hs : slope L c g = a := by simp [slope,he]
  rw [hs]
  exact ⟨ha,fun z => by rw [he,he,mul_zero,zero_add]⟩

theorem slope_one : slope L c 1 = 1 := by simp [slope,action_one]

theorem slope_mul (g h : L.G.Points) : slope L c (g*h) =
    slope L c g * slope L c h := by
  have he := (affine_data L c g).2
  change affineAction L c (g*h) 1 - affineAction L c (g*h) 0 = _
  rw [action_mul,action_mul,he,he (affineAction L c h 0),add_sub_add_right_eq_sub,← mul_sub]
  rfl

theorem action_translation {g : L.G.Points} (hg : slope L c g = 1) (z : ℂ) :
    affineAction L c g z = z + affineAction L c g 0 := by
  rw [(affine_data L c g).2 z, hg, one_mul]

theorem conjugate_translation {v : L.G.Points} {b : ℂ}
    (hv : ∀ z, affineAction L c v z = z+b) (x : L.G.Points) (z : ℂ) :
    affineAction L c (x*v*x⁻¹) z = z + slope L c x * b := by
  rw [action_mul,action_mul,hv]
  have hid : affineAction L c x (affineAction L c x⁻¹ z) = z := by
    rw [← action_mul,mul_inv_cancel,action_one]
  have he := (affine_data L c x).2
  rw [he] at hid
  rw [he,mul_add,add_right_comm,hid]

theorem commute_iff {u : L.G.Points} {b : ℂ} (hb : b ≠ 0)
    (hu : ∀ z, affineAction L c u z = z+b) (v : L.G.Points) :
    Commute v u ↔ slope L c v = 1 := by
  constructor
  · intro h
    have he := conjugate_translation L c hu v 0
    rw [h.eq, mul_inv_cancel_right,hu,zero_add,zero_add] at he
    exact mul_right_cancel₀ hb (by rw [one_mul]; exact he.symm)
  · intro h
    apply action_ext L c
    intro z
    rw [action_mul,action_mul,hu,hu,action_translation L c h,
      action_translation L c h z,add_right_comm]

theorem translation_pow {v : L.G.Points} (hv : slope L c v = 1) (m : ℕ) (z : ℂ) :
    affineAction L c (v ^ m) z = z + m * affineAction L c v 0 := by
  induction m with
  | zero => simp [action_one]
  | succ m ih =>
    rw [pow_succ', action_mul,action_translation L c hv,ih,
      Nat.cast_succ,add_mul,one_mul,add_assoc]

end NonlinearBKNMorphism.Examples.EllipticSections.AffineRadical
