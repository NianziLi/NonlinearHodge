import NonlinearBKNMorphism.Examples.EllipticSections.MeanZero
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Zariski density of elliptic translation monodromy

We test density by homogeneous polynomials in an arbitrary holomorphic
projective model. The explicit plane model uses the functions ℘ and ℘′.
The lifts at the lattice points are regular after clearing the poles.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.EllipticSections
open Subexamples.Conic.Elliptic Complex Filter Topology Set
open scoped Projectivization
variable {M : PeriodPair} {a : Base M}

/-- A one-variable analytic set in covering coordinates which contains
all periods of the translation representation is the whole elliptic curve. -/
theorem analytic_dense (ha : ¬ IsOfFinAddOrder a) (S : Set (Base M))
    (hs : range (Translations.period a) ⊆ S)
    (hlocal : ∀ z : ℂ, ∃ f : ℂ → ℂ, AnalyticAt ℂ f z ∧
      ∀ᶠ t in 𝓝 z, projection M t ∈ S ↔ f t = 0) : S = univ := by
  let T := projection M ⁻¹' S
  have interior_of_acc (z : ℂ) (hz : AccPt z (𝓟 T)) : z ∈ interior T := by
    obtain ⟨f,hf,he⟩ := hlocal z
    rcases hf.eventually_eq_zero_or_eventually_ne_zero with h|h
    · rw [mem_interior_iff_mem_nhds]
      filter_upwards [he,h] with t ht ht' using ht.mpr ht'
    have hp := accPt_iff_frequently_nhdsNE.mp hz
    obtain ⟨t,ht,he',hn⟩ := (hp.and_eventually
      ((he.filter_mono nhdsWithin_le_nhds).and h)).exists
    exact (hn (he'.mp ht)).elim
  have hc : IsClosed (interior T) := by
    apply isClosed_iff_accPt.mpr
    intro z hz
    exact interior_of_acc z (hz.mono (principal_mono.mpr interior_subset))
  obtain ⟨σ,K,_,hk,hσ,hK⟩ := Hamiltonian.bounded_lifts M
  have hi : Function.Injective σ := Function.LeftInverse.injective hσ
  have hin := (Translations.range_infinite ha).image hi.injOn
  obtain ⟨z,_,hz⟩ := hin.exists_accPt_of_subset_isCompact hk
    (by rintro _ ⟨y,_,rfl⟩; exact hK y)
  have ht : σ '' range (Translations.period a) ⊆ T := by
    rintro _ ⟨y,hy,rfl⟩
    change projection M (σ y) ∈ S
    rw [hσ]
    exact hs hy
  have hi' := interior_of_acc z (hz.mono (principal_mono.mpr ht))
  have he := IsClopen.eq_univ ⟨hc,isOpen_interior⟩ ⟨z,hi'⟩
  apply Set.eq_univ_of_forall
  intro y
  obtain ⟨u,rfl⟩ := (covering M).surjective y
  exact (show u ∈ T from interior_subset (he.symm ▸ mem_univ u))

variable {ι : Type*}

abbrev Projective := Projectivization ℂ (ι → ℂ)

/-- Holomorphic maps to projective space in local homogeneous coordinates. -/
def ProjectiveMap (e : Base M → Projective (ι := ι)) : Prop :=
  ∀ z : ℂ, ∃ u : ℂ → ι → ℂ, (∀ i, AnalyticAt ℂ (fun t ↦ u t i) z) ∧
    ∀ᶠ t in 𝓝 z, ∃ h : u t ≠ 0, Projectivization.mk ℂ (u t) h = e (projection M t)

def Vanishes (P : MvPolynomial ι ℂ) (x : Projective (ι := ι)) : Prop :=
  ∀ (v : ι → ℂ) (hv : v ≠ 0), Projectivization.mk ℂ v hv = x →
    MvPolynomial.aeval v P = 0

theorem vanishes_iff {P : MvPolynomial ι ℂ} {d : ℕ} (hp : P.IsHomogeneous d)
    {v : ι → ℂ} (hv : v ≠ 0) :
    Vanishes P (Projectivization.mk ℂ v hv) ↔ MvPolynomial.aeval v P = 0 := by
  refine ⟨fun h ↦ h v hv rfl,?_⟩
  intro h w hw he
  obtain ⟨c,rfl⟩ := (Projectivization.mk_eq_mk_iff' ℂ w v hw hv).mp he
  rw [hp.aeval_smul,h,smul_zero]

variable {e : Base M → Projective (ι := ι)}

theorem projective_dense (ha : ¬ IsOfFinAddOrder a) (he : ProjectiveMap e)
    {P : MvPolynomial ι ℂ} {d : ℕ} (hp : P.IsHomogeneous d)
    (hz : ∀ n, Vanishes P (e (Translations.period a n))) (y : Base M) :
    Vanishes P (e y) := by
  let S := {x | Vanishes P (e x)}
  have hs : range (Translations.period a) ⊆ S := by
    rintro _ ⟨n,rfl⟩
    exact hz n
  have he' : S = univ := by
    apply analytic_dense ha S hs
    intro z
    obtain ⟨u,hu,h⟩ := he z
    refine ⟨fun t ↦ MvPolynomial.aeval (u t) P, AnalyticAt.aeval_mvPolynomial hu P,?_⟩
    filter_upwards [h] with t ht
    obtain ⟨ht,heq⟩ := ht
    change Vanishes P (e (projection M t)) ↔ _
    rw [← heq]
    exact vanishes_iff hp ht
  exact (show y ∈ S from he'.symm ▸ mem_univ y)

/-- Common zero locus of the homogeneous equations vanishing on A. -/
def projectiveClosure (A : Set (Projective (ι := ι))) : Set (Projective (ι := ι)) :=
  {x | ∀ (d : ℕ) (P : MvPolynomial ι ℂ), P.IsHomogeneous d →
    (∀ y ∈ A, Vanishes P y) → Vanishes P x}

theorem closure_eq (ha : ¬ IsOfFinAddOrder a) (he : ProjectiveMap e) :
    projectiveClosure (range (e ∘ Translations.period a)) = projectiveClosure (range e) := by
  ext x
  constructor
  · intro hx d P hp h
    apply hx d P hp
    rintro _ ⟨n,rfl⟩
    exact h _ ⟨_,rfl⟩
  · intro hx d P hp h
    apply hx d P hp
    rintro _ ⟨y,rfl⟩
    exact projective_dense ha he hp (fun n ↦ h _ ⟨n,rfl⟩) y

open scoped PeriodPair

namespace Weierstrass

abbrev Plane := Projective (ι := Fin 3)

def coordinates (M : PeriodPair) (z : ℂ) : Fin 3 → ℂ := by
  classical
  exact if z ∈ M.lattice then ![0,-2,0] else ![℘[M] z,℘'[M] z,1]

theorem nonzero (M : PeriodPair) (z : ℂ) : coordinates M z ≠ 0 := by
  intro h
  by_cases hz : z ∈ M.lattice
  · have h' := congrFun h 1
    norm_num [coordinates,hz] at h'
  · have h' := congrFun h 2
    simp [coordinates,hz] at h'

theorem periodic {s t : ℂ} (h : projection M s = projection M t) :
    coordinates M s = coordinates M t := by
  have hz : s - t ∈ M.lattice :=
    (QuotientAddGroup.eq_zero_iff (N := group M) _).mp
      (show projection M (s-t) = 0 by rw [map_sub,h,sub_self])
  let l : M.lattice := ⟨_,hz⟩
  have he : s = t + l.val := (add_sub_cancel t s).symm
  have hm : t + l.val ∈ M.lattice ↔ t ∈ M.lattice :=
    M.lattice.toAddSubgroup.add_mem_cancel_right l.property
  rw [he]
  simp only [coordinates,M.weierstrassP_add_coe,M.derivWeierstrassP_add_coe]
  rw [hm]

def model (M : PeriodPair) (x : Base M) : Plane :=
  let z := ((covering M).surjective x).choose
  Projectivization.mk ℂ (coordinates M z) (nonzero M z)

theorem model_projection (M : PeriodPair) (z : ℂ) :
    model M (projection M z) = Projectivization.mk ℂ (coordinates M z) (nonzero M z) := by
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  exact ⟨1,by rw [one_smul]; exact (periodic ((covering M).surjective (projection M z)).choose_spec).symm⟩

def nearPole (M : PeriodPair) (z t : ℂ) : Fin 3 → ℂ :=
  ![(t-z)^3 * (℘[M - z] t - 1 / z^2) + (t-z),
    (t-z)^3 * ℘'[M - z] t - 2,(t-z)^3]

theorem pole_coord (z : ℂ) (hz : z ∈ M.lattice) (t : ℂ) (ht : t ∉ M.lattice) :
    nearPole M z t = (t-z)^3 • coordinates M t := by
  have hne : t-z ≠ 0 := sub_ne_zero.mpr (fun h ↦ ht (h.symm ▸ hz))
  have hp := M.weierstrassPExcept_def ⟨z,hz⟩ t
  have hd := M.derivWeierstrassPExcept_def ⟨z,hz⟩ t
  simp only at hp hd
  funext i
  fin_cases i <;> simp [nearPole,coordinates,ht,hp,hd] <;> field_simp <;> ring

theorem holomorphic (M : PeriodPair) : ProjectiveMap (model M) := by
  intro z
  by_cases hz : z ∈ M.lattice
  · refine ⟨nearPole M z, ?_, ?_⟩
    · have hp := M.analyticAt_weierstrassPExcept z
      have hd := M.analyticAt_derivWeierstrassPExcept z
      intro i
      fin_cases i <;> simp [nearPole] <;> fun_prop
    filter_upwards [M.compl_lattice_sdiff_singleton_mem_nhds z] with t ht
    have hs : ∃ c : ℂ, c ≠ 0 ∧ c • coordinates M t = nearPole M z t := by
      by_cases he : t = z
      · subst t
        exact ⟨1,one_ne_zero,by simp [coordinates,hz,nearPole]⟩
      exact ⟨(t-z)^3,pow_ne_zero _ (sub_ne_zero.mpr he),
        (pole_coord z hz t (fun hm ↦ ht ⟨hm,he⟩)).symm⟩
    obtain ⟨c,hc,he⟩ := hs
    refine ⟨by rw [← he]; exact smul_ne_zero hc (nonzero M t), ?_⟩
    rw [model_projection]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨c,he⟩
  · refine ⟨fun t ↦ ![℘[M] t,℘'[M] t,1],?_,?_⟩
    · have hp := M.analyticOnNhd_weierstrassP z hz
      have hd := M.analyticOnNhd_derivWeierstrassP z hz
      intro i
      fin_cases i <;> simp <;> fun_prop
    filter_upwards [M.isClosed_lattice.isOpen_compl.mem_nhds hz] with t ht
    change t ∉ M.lattice at ht
    have he : coordinates M t = ![℘[M] t,℘'[M] t,1] := by simp [coordinates,ht]
    refine ⟨he ▸ nonzero M t,?_⟩
    rw [model_projection]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨1,by rw [one_smul,he]⟩

theorem cubic (M : PeriodPair) (t : ℂ) :
    let x := coordinates M t
    x 1 ^ 2 * x 2 = 4 * x 0 ^ 3 - M.g₂ * x 0 * x 2 ^ 2 - M.g₃ * x 2 ^ 3 := by
  by_cases h : t ∈ M.lattice
  · simp [coordinates,h]
  · simp [coordinates,h,M.derivWeierstrassP_sq t h]

theorem closure_model (ha : ¬ IsOfFinAddOrder a) :
    projectiveClosure (range (model M ∘ Translations.period a)) =
      projectiveClosure (range (model M)) :=
  closure_eq ha (holomorphic M)

end Weierstrass

end NonlinearBKNMorphism.Examples.EllipticSections
