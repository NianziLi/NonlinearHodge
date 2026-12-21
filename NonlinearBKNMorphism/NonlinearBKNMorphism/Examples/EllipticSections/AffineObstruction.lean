import NonlinearBKNMorphism.Examples.EllipticSections.AffineAction
import NonlinearBKNMorphism.Examples.EllipticSections.MatrixParameter
import NonlinearBKNMorphism.Examples.EllipticSections.CyclicClosure
import NonlinearBKNMorphism.Examples.EllipticSections.EntireParameters
import NonlinearBKNMorphism.Examples.EllipticSections.CompactTranslations
import NonlinearBKNMorphism.Examples.EllipticSections.PeriodMonodromy

/-!
# Example 4.21 excludes every reductive presentation of Kähler type

Suppose a faithful action on a complex line contains a nonzero translation.
A nonconstant one-parameter group with positive real times in the compact
real form cannot consist of translations: its intersection with the compact
real form would give an unbounded ray inside a compact translation group.
Its linear part therefore attains every nonzero scalar. The centralizer
of the given translation then consists of all translations. It is a
connected closed normal subgroup whose elements are conjugate to all their
positive powers, contradicting triviality of the unipotent radical.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.EllipticSections.AffineRadical

open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles.AffineCoordinates
open Subexamples.Conic.Elliptic Set

universe u

variable {B : KahlerBase.{u}} (L : ReductiveOfKahlerType B) (c : LineChart L.Y)

private theorem coord_injective : Function.Injective L.G.coord :=
  fun _ _ h => Subtype.ext ((linearUnitCoordinates _).injective h)

/-- A one-parameter group contained in the translations cannot be
nonconstant and have all positive real parameters in a compact real form. -/
private theorem no_translation_parameter (K : Set L.G.Points)
    (hk : IsCompact (L.G.coord '' K))
    (hm : ∀ g h : L.G.Points, g ∈ K → h ∈ K → g*h ∈ K)
    (f : ℂ → L.G.Points) (hf : Differentiable ℂ (L.G.coord ∘ f))
    (hadd : ∀ z w, f (z+w) = f z * f w) (hne : ∃ z, f z ≠ 1)
    (hr : ∀ t : ℝ, 0 < t → f t ∈ K) (hs : ∀ z, slope L c (f z) = 1) :
    False := by
  obtain ⟨a,ha⟩ := additive_linear (parameter_hol L c f hf 0) (by
    intro z w
    rw [hadd,action_mul, action_translation L c (hs z),add_comm])
  have ht (z y : ℂ) : affineAction L c (f z) y = y + a*z := by
    rw [action_translation L c (hs z),ha]
  have hne' : a ≠ 0 := by
    obtain ⟨z,hz⟩ := hne
    intro e
    apply hz
    exact action_ext L c (fun y => by rw [ht,e,zero_mul,add_zero,action_one])
  have hinj : Function.Injective (L.G.coord ∘ f) := by
    intro x y h
    have e := coord_injective L h
    apply mul_left_cancel₀ hne'
    rw [← ha, ← ha, e]
  let u := f 1
  have hu (z : ℂ) : affineAction L c u z = z+a := by rw [show u = f 1 from rfl, ht,mul_one]
  have hc (z : ℂ) : Commute (f z) u := (commute_iff L c hne' hu _).mpr (hs z)
  apply compact_translations_impossible (L.G.coord ∘ f) hf.continuous hinj _
    (CyclicClosure.compact_commutant u K hk)
  · rintro _ ⟨v,⟨_,hv⟩,rfl⟩
    have h := (commute_iff L c hne' hu v).mp hv
    refine ⟨affineAction L c v 0 / a, congrArg L.G.coord (action_ext L c ?_)⟩
    intro y
    rw [ht,mul_div_cancel₀ _ hne',action_translation L c h y]
  · intro t hp
    exact ⟨f t,⟨hr t hp,hc t⟩,rfl⟩
  · rintro z w ⟨v,⟨hv,_⟩,ev⟩ ⟨x,⟨hx,_⟩,ex⟩
    have ev' : v = f z := coord_injective L ev
    have ex' : x = f w := coord_injective L ex
    subst v x
    exact ⟨f (z+w),⟨by rw [hadd]; exact hm _ _ hv hx,hc (z+w)⟩,rfl⟩
  · intro z
    obtain ⟨T,hT,eT⟩ := CyclicClosure.continuous_left (f z).val
    refine ⟨T,hT,fun w => ?_⟩
    simp only [Function.comp_apply,hadd]
    exact eT (f w).val


private theorem orbit_connected {u : L.G.Points} {b : ℂ} (hb : b ≠ 0)
    (hu : ∀ z, affineAction L c u z = z+b)
    (f : ℂ → L.G.Points) (hf : Differentiable ℂ (L.G.coord ∘ f))
    (hs : ∀ d : ℂ, d ≠ 0 → ∃ z, slope L c (f z) = d) :
    IsConnected (L.G.coord '' {v | Commute v u}) := by
  let p := fun z => f z * u * (f z)⁻¹
  have hp : Continuous (L.G.coord ∘ p) := by
    exact CyclicClosure.continuous_mul (fun z => (f z).val * u.val)
      (fun z => (f z).val⁻¹)
      (CyclicClosure.continuous_mul (fun z => (f z).val) (fun _ => u.val)
        hf.continuous continuous_const)
      (CyclicClosure.continuous_inv (fun z => (f z).val) hf.continuous)
  have ht (z y : ℂ) : affineAction L c (p z) y = y + slope L c (f z) * b :=
    conjugate_translation L c hu _ _
  have hd (d : ℂ) (hne : d ≠ 0) :
      ∃ z : ℂ, ∀ y, affineAction L c (p z) y = y + d := by
    obtain ⟨z,hz⟩ := hs (d/b) (div_ne_zero hne hb)
    exact ⟨z,fun y => by rw [ht,hz,div_mul_cancel₀ _ hb]⟩
  have hdecomp (d : ℂ) : ∃ x y : ℂ, x ≠ 0 ∧ y ≠ 0 ∧ x+y=d := by
    by_cases h : d = 0
    · exact ⟨1,-1,one_ne_zero,neg_ne_zero.mpr one_ne_zero,by rw [h,add_neg_cancel]⟩
    · have hn := div_ne_zero h (show (2 : ℂ) ≠ 0 by norm_num)
      exact ⟨d/2,d/2,hn,hn,add_halves _⟩
  have hc (z : ℂ) : Commute (p z) u := by
    apply action_ext L c
    intro y
    rw [action_mul L c (p z) u,action_mul L c u (p z),ht z,hu,hu,ht z,add_right_comm]
  let q := fun s : ℂ × ℂ => L.G.coord (p s.1 * p s.2)
  have hq : Continuous q :=
    CyclicClosure.continuous_mul (fun s : ℂ × ℂ => (p s.1).val) (fun s => (p s.2).val)
      (hp.comp continuous_fst) (hp.comp continuous_snd)
  have he : L.G.coord '' {v | Commute v u} = range q := by
    apply Subset.antisymm
    · rintro _ ⟨v,hv,rfl⟩
      have h := (commute_iff L c hb hu v).mp hv
      obtain ⟨x,y,hx,hy,e⟩ := hdecomp (affineAction L c v 0)
      obtain ⟨z,hz⟩ := hd x hx
      obtain ⟨w,hw⟩ := hd y hy
      refine ⟨(w,z),congrArg L.G.coord (action_ext L c ?_)⟩
      intro t
      change affineAction L c (p w * p z) t = _
      rw [action_mul,hw,hz,add_assoc,e,action_translation L c h t]
    · rintro _ ⟨⟨w,z⟩,rfl⟩
      exact ⟨p w * p z,(hc w).mul_left (hc z),rfl⟩
  rw [he]
  exact isConnected_range hq


private theorem translation_trivial {u : L.G.Points} {b : ℂ} (hb : b ≠ 0)
    (hu : ∀ z, affineAction L c u z = z+b)
    (f : ℂ → L.G.Points) (hf : Differentiable ℂ (L.G.coord ∘ f))
    (hs : ∀ d : ℂ, d ≠ 0 → ∃ z, slope L c (f z) = d) :
    u = 1 := by
  apply CyclicClosure.centralizer_trivial u (orbit_connected L c hb hu f hf hs)
  · intro x v hv
    have h := (commute_iff L c hb hu v).mp hv
    apply (commute_iff L c hb hu _).mpr
    rw [slope_mul,slope_mul,h,mul_one,← slope_mul,mul_inv_cancel,slope_one]
  · intro v hv m hm
    have h := (commute_iff L c hb hu v).mp hv
    have hn : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    obtain ⟨z,hz⟩ := hs (m : ℂ)⁻¹ (inv_ne_zero hn)
    refine ⟨f z,?_⟩
    apply (mul_inv_eq_iff_eq_mul).mp
    apply action_ext L c
    intro y
    rw [conjugate_translation L c (translation_pow L c h m),
      hz,inv_mul_cancel_left₀ hn,action_translation L c h y]

/-- No element in a reductive presentation of Kähler type can act as a
nontrivial translation in any biholomorphic coordinate on the line fiber. -/
theorem no_translation {b : ℂ} (hb : b ≠ 0) (u : L.G.Points) :
    ¬ ∀ z, affineAction L c u z = z+b := by
  intro hu
  have hu' : u ≠ 1 := by
    intro he
    have h := hu 0
    rw [he,action_one,zero_add] at h
    exact hb h.symm
  obtain ⟨ω,_,hk⟩ := L.hasMetric
  obtain ⟨f,h0,hadd,hf,hne,hr⟩ := L.G.exists_real_parameter L.connected ⟨u,hu'⟩
    (stabilizer L ω) hk (stabilizer_pow L ω)
  have hnon := no_translation_parameter L c (stabilizer L ω) hk.1
    (fun _ _ => stabilizer_mul L ω) f hf hadd hne hr
  have hdiff : Differentiable ℂ (fun z => slope L c (f z)) :=
    (parameter_hol L c f hf 1).sub (parameter_hol L c f hf 0)
  apply hu'
  apply translation_trivial L c hb hu f hf
  exact multiplicative_surjective hdiff (by rw [h0,slope_one])
    (fun z w => by rw [hadd,slope_mul]) hnon


/-- Example 4.21 is excluded for every identification of fundamental
groups and every biholomorphic identification of the reference fiber.
The target is the original definition of a reductive presentation. -/
theorem no_definition520_lift (P : PeriodPair) {b : ℂ} (hb : b ≠ 0) (s : ℂ)
    (φ : FundamentalGroup (Base P) (projection P s) →* B.PiOne)
    (hρ : ∀ γ y, L.act (L.ρ (φ γ)) (c.e.symm y) =
      c.e.symm (y + Monodromy.displacement P b γ)) : False := by
  let δ : FundamentalGroup (Base P) (projection P s) :=
    .of (.mk (Monodromy.loop P s (1,0)))
  apply no_translation L c hb (L.ρ (φ δ))
  intro y
  change c.e (L.act (L.ρ (φ δ)) (c.e.symm y)) = _
  rw [hρ,Equiv.apply_symm_apply,show Monodromy.displacement P b δ = b from
    (Monodromy.generators P s b).1]

open unitInterval in
/-- Direct obstruction in terms of horizontal path lifting. Even without
supposing that the proposed assignment of classes preserves multiplication,
the end points of lifted loops cannot be the monodromy of such an object. -/
theorem no_definition520_transport (P : PeriodPair) {b : ℂ} (hb : b ≠ 0) (s : ℂ)
    (φ : FundamentalGroup (Base P) (projection P s) → B.PiOne)
    (h : ∀ (γ : Path (projection P s) (projection P s)) (y : ℂ),
      ∃ η : Path (Affine.fiber P b s y)
        (Affine.fiber P b s (affineAction L c (L.ρ (φ (.of (.mk γ)))) y)),
        ∃ u : C(I,ℂ), projection P ∘ u = γ ∧ u 0 = s ∧ Affine.leaf P b y ∘ u = η) :
    False := by
  let γ := Monodromy.loop P s (1,0)
  let δ : FundamentalGroup (Base P) (projection P s) := .of (.mk γ)
  apply no_translation L c hb (L.ρ (φ δ))
  intro y
  obtain ⟨η,hη⟩ := h γ y
  obtain ⟨ξ,_,hξ⟩ := Monodromy.affine_lift P b s y γ
  have e := Monodromy.horizontal_unique P (Affine.leaf P b y) s γ η ξ hη hξ
  have et := congrFun e 1
  rw [η.target,ξ.target] at et
  have hd : Monodromy.displacement P b δ = b := (Monodromy.generators P s b).1
  rw [← hd]
  exact (Affine.fiber_bijective P b s).1 (Subtype.ext et)

end NonlinearBKNMorphism.Examples.EllipticSections.AffineRadical
