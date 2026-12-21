import NonlinearBKNMorphism.Examples.Sections.Translations
import Mathlib.NumberTheory.Real.Irrational

/-!
# Translation bundles on the square torus (Examples 4.20 and 4.21)

Construct the total space as the quotient by the graph of the two
periods. A real-linear correction gives the topological trivialization.
The locally flat coordinates retain the translation monodromy.
-/
noncomputable section

namespace NonlinearBKNMorphism.Examples.Translations

open Square Complex
open scoped Manifold ContDiff

/-- A point of infinite order in the square elliptic curve. -/
theorem sqrt_two_infinite : ¬ IsOfFinAddOrder (Square.π (Real.sqrt 2)) := by
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  rintro ⟨n, hn, he⟩
  rw [← map_nsmul] at he
  obtain ⟨⟨m, hm⟩, _⟩ := (lattice_iff _).mp ((QuotientAddGroup.eq_zero_iff _).mp he)
  apply (irrational_sqrt_two.natCast_mul hn.ne').ne_int m
  simpa [nsmul_eq_mul] using hm.symm

theorem square_example :
    (Set.range (period (Square.π (Real.sqrt 2)))).Infinite ∧
      ∀ n (A : Torus → Matrix (Fin n) (Fin n) ℂ),
        (∀ i j, MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z => A z i j)) →
        ¬ Function.Injective A := by
  let : CompactSpace Torus := Square.compact
  let : ConnectedSpace Torus := covering.surjective.connectedSpace covering.continuous
  exact elliptic_translation sqrt_two_infinite

def basePeriod : (ℤ × ℤ) →+ ℂ where
  toFun n := n.1 + n.2 * I
  map_zero' := by simp
  map_add' n m := by simp; ring

theorem lattice_eq_period : lattice = basePeriod.range := by
  ext z
  rw [lattice_iff]
  constructor
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    exact ⟨(m, n), by apply Complex.ext <;> simp [basePeriod, hm, hn]⟩
  · rintro ⟨⟨m, n⟩, rfl⟩
    exact ⟨⟨m, by simp [basePeriod]⟩, ⟨n, by simp [basePeriod]⟩⟩

variable {Y : Type*} [AddCommGroup Y]

/-- Graph of the representation in ℂ × Y. -/
def deck (a : Y) := basePeriod.prod (period a)

abbrev Total (a : Y) := (ℂ × Y) ⧸ (deck a).range

abbrev orbitMap (a : Y) : ℂ × Y →+ Total a := QuotientAddGroup.mk' (deck a).range

theorem deck_eq (a : Y) (s : ℂ) (z : Y) (n : ℤ × ℤ) :
    orbitMap a (s + basePeriod n, z + period a n) = orbitMap a (s, z) := by
  change orbitMap a ((s,z) + deck a n) = _
  have he : orbitMap a (deck a n) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr ⟨n, rfl⟩
  rw [map_add, he, add_zero]

def projection (a : Y) : Total a →+ Torus :=
  QuotientAddGroup.lift (deck a).range (Square.π.comp (AddMonoidHom.fst ℂ Y)) <| by
    rintro _ ⟨n, rfl⟩
    change Square.π (basePeriod n) = 0
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    rw [lattice_eq_period]
    exact ⟨n,rfl⟩

@[simp] theorem projection_mk (a : Y) (s : ℂ) (z : Y) :
    projection a (orbitMap a (s,z)) = Square.π s := rfl

/-- On every fiber the map z ↦ [(s,z)] is bijective. -/
theorem fiber_bijective (a : Y) (s : ℂ) :
    Function.Bijective (fun z : Y => (⟨orbitMap a (s,z), rfl⟩ :
      {x : Total a // projection a x = Square.π s})) := by
  constructor
  · intro z w h
    have e : orbitMap a (s,z) = orbitMap a (s,w) := congrArg Subtype.val h
    obtain ⟨n, hn⟩ := QuotientAddGroup.eq.mp e
    have hb : basePeriod n = 0 := by simpa [deck] using congrArg Prod.fst hn
    have hn0 : n = 0 := by
      apply Prod.ext
      · simpa [basePeriod] using congrArg re hb
      · simpa [basePeriod] using congrArg im hb
    have hzw : 0 = -z + w := by simpa [hn0, deck] using congrArg Prod.snd hn
    exact (neg_add_eq_zero.mp hzw.symm)
  · rintro ⟨x,hx⟩
    induction x using QuotientAddGroup.induction_on with
    | _ p =>
      obtain ⟨t,z⟩ := p
      change Square.π t = Square.π s at hx
      have h := QuotientAddGroup.eq.mp hx
      rw [lattice_eq_period] at h
      obtain ⟨n, hn⟩ := h
      refine ⟨z + period a n, Subtype.ext ?_⟩
      have e := deck_eq a t z n
      rw [hn, add_neg_cancel_left] at e
      exact e

/-- Deck transformations have identity differential in the lifted
affine coordinates for either fiber. They preserve the vertical form
and the horizontal plane. -/
theorem deck_differential (b : ℂ) (n : ℤ × ℤ) (p v w : ℂ × ℂ) :
    let J := fderiv ℝ (fun q : ℂ × ℂ => q + deck b n) p
    Square.area (J v).2 (J w).2 = Square.area v.2 w.2 ∧
    (J (v.1,0)).2 = 0 := by
  have h : HasFDerivAt (fun q : ℂ × ℂ => q + deck b n) (ContinuousLinearMap.id ℝ _) p :=
    (hasFDerivAt_id (𝕜 := ℝ) p).add_const _
  simp [h.fderiv]

variable (a : Y) (h : ℂ →+ Y) (hh : ∀ n, h (basePeriod n) = period a n)

/-- A topological gauge on the cover. The correction h is generally
not holomorphic. -/
def gauge : Total a →+ Torus × Y :=
  QuotientAddGroup.lift (deck a).range
    ((Square.π.comp (AddMonoidHom.fst ℂ Y)).prod
      ((AddMonoidHom.snd ℂ Y) - h.comp (AddMonoidHom.fst ℂ Y))) (by
    rintro _ ⟨n, rfl⟩
    change (Square.π (basePeriod n), period a n - h (basePeriod n)) = 0
    rw [hh, sub_self]
    have e : Square.π (basePeriod n) = 0 := by
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      rw [lattice_eq_period]
      exact ⟨n,rfl⟩
    rw [e]
    rfl)

@[simp] theorem gauge_mk (s : ℂ) (z : Y) :
    gauge a h hh (orbitMap a (s,z)) = (Square.π s, z - h s) := rfl

theorem gauge_bijective : Function.Bijective (gauge a h hh) := by
  constructor
  · intro x y
    induction x using QuotientAddGroup.induction_on with
    | _ p =>
      induction y using QuotientAddGroup.induction_on with
      | _ q =>
        obtain ⟨s, z⟩ := p
        obtain ⟨t, w⟩ := q
        intro he
        change (Square.π s, z - h s) = (Square.π t, w - h t) at he
        obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
        have had := QuotientAddGroup.eq.mp he₁
        rw [lattice_eq_period] at had
        obtain ⟨n, hn⟩ := had
        have hw : z + period a n = w := by
          rw [← hh, hn, map_add, map_neg]
          calc
            _ = z - h s + h t := by abel
            _ = _ := by rw [he₂, sub_add_cancel]
        have e := deck_eq a s z n
        rw [hn, add_neg_cancel_left, hw] at e
        exact e.symm
  · rintro ⟨x,y⟩
    obtain ⟨s,rfl⟩ := covering.surjective x
    exact ⟨orbitMap a (s, y + h s), by rw [gauge_mk, add_sub_cancel_right]⟩

variable [TopologicalSpace Y] [IsTopologicalAddGroup Y]

/-- A global topological product. In flat coordinates the overlap
translations are the original periods. -/
def trivialization (hc : Continuous h) : Total a ≃ₜ Torus × Y := by
  let e := Equiv.ofBijective (gauge a h hh) (gauge_bijective a h hh)
  refine ⟨e, ?_, ?_⟩
  · apply (QuotientAddGroup.isQuotientMap_mk (deck a).range).continuous_iff.mpr
    exact (covering.continuous.comp continuous_fst).prodMk
      (continuous_snd.sub (hc.comp continuous_fst))
  · have hq : IsOpenQuotientMap (Prod.map Square.π (id : Y → Y)) :=
      (covering.isOpenQuotientMap Square.π lattice).prodMap IsOpenQuotientMap.id
    apply hq.continuous_comp_iff.mp
    have eq : e.symm ∘ Prod.map Square.π (id : Y → Y) =
        fun p : ℂ × Y => orbitMap a (p.1, p.2 + h p.1) := by
      funext p
      apply e.injective
      rw [Function.comp_apply, Equiv.apply_symm_apply]
      change (Square.π p.1, p.2) = gauge a h hh (orbitMap a (p.1, p.2 + h p.1))
      rw [gauge_mk, add_sub_cancel_right]
    change Continuous (e.symm ∘ Prod.map Square.π (id : Y → Y))
    rw [eq]
    exact QuotientAddGroup.continuous_mk.comp
      (continuous_fst.prodMk (continuous_snd.add (hc.comp continuous_fst)))

theorem trivialization_fst (hc : Continuous h) (x : Total a) :
    (trivialization a h hh hc x).1 = projection a x := by
  induction x using QuotientAddGroup.induction_on
  rfl

/-- The map z ↦ Re(z)b for the affine-line fiber. -/
def affineGauge (b : ℂ) : ℂ →+ ℂ where
  toFun z := z.re * b
  map_zero' := by simp
  map_add' z w := by simp [add_mul]

theorem affineGauge_period (b : ℂ) (n : ℤ × ℤ) :
    affineGauge b (basePeriod n) = period b n := by
  simp [affineGauge, basePeriod, period, zsmul_eq_mul]

def affine_trivialization (b : ℂ) : Total b ≃ₜ Torus × ℂ :=
  trivialization b (affineGauge b) (affineGauge_period b)
    (by change Continuous (fun z : ℂ => (z.re : ℂ) * b); fun_prop)

def elliptic_trivialization (b : ℂ) : Total (Square.π b) ≃ₜ Torus × Torus :=
  trivialization (Square.π b) (Square.π.comp (affineGauge b))
    (fun n => by rw [AddMonoidHom.comp_apply, affineGauge_period]; exact map_zsmul _ _ _)
    (covering.continuous.comp (by change Continuous (fun z : ℂ => (z.re : ℂ) * b); fun_prop))

theorem total_compact (b : ℂ) : CompactSpace (Total (Square.π b)) := by
  let : CompactSpace Torus := Square.compact
  exact (elliptic_trivialization b).symm.compactSpace

end NonlinearBKNMorphism.Examples.Translations
