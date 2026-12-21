import NonlinearBKNMorphism.Geometry.HarmonicMetric.RuledLineBundle
import NonlinearBKNMorphism.Geometry.HarmonicMetric.RuledProjectiveParams

/-!
# The total space of the polarization in lifted frames

The homogeneous parametrizations are holomorphic and jointly surjective.
Two inputs give the same point exactly when they differ by the prescribed
period, frame change and simultaneous scaling of vector and linear value.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled

open Filter Set Topology Examples
open scoped Manifold ContDiff NonlinearBKNMorphism.Examples.Square

local notation "F" => (ℂ × ℂ)
local notation "M" => ((ℂ × ℂ) × ℂ)
local notation "J" => 𝓘(ℂ,ℂ)
local notation "B" => (ModelWithCorners.prod J J)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

namespace Atlas
variable (A : Atlas S)

variable [IsManifold J ∞ S]

set_option maxHeartbeats 900000

theorem lineVector_eq_iff (i j s : S) (hi : s ∈ A.U i) (hj : s ∈ A.U j)
    (z z' : ℂ) {v v' : F} (hv : v ≠ 0) (hv' : v' ≠ 0) (l l' : ℂ) :
    A.lineVector i s z v l = A.lineVector j s z' v' l' ↔
      A.LineRelated i j s z v l z' v' l' := by
  obtain ⟨p,hp⟩ := A.lineDomain_cover (A.project i s z v)
  rw [A.lineRelated_iff hi hj hv hv' hp]
  constructor
  · intro h
    have e : A.project i s z v = A.project j s z' v' := congrArg A.lineCore.proj h
    have h' := congrArg (A.lineCore.localTriv p) h
    rw [A.read_lineVector i s hi z hv hp,A.read_lineVector j s hj z' hv' (p := p) (e ▸ hp)] at h'
    exact ⟨e,(Prod.mk.inj h').2⟩
  · rintro ⟨e,h⟩
    have hq : A.project j s z' v' ∈ A.lineDomain p := e ▸ hp
    apply (A.lineCore.localTriv p).toOpenPartialHomeomorph.injOn
    · exact hp
    · exact hq
    change A.lineCore.localTriv p _ = A.lineCore.localTriv p _
    rw [A.read_lineVector i s hi z hv hp,A.read_lineVector j s hj z' hv' hq,e,h]

theorem lineVector_identifications (i j s s' : S) (hi : s ∈ A.U i) (hj : s' ∈ A.U j)
    (z z' : ℂ) {v v' : F} (hv : v ≠ 0) (hv' : v' ≠ 0) (l l' : ℂ) :
    A.lineVector i s z v l = A.lineVector j s' z' v' l' ↔
      s = s' ∧ A.LineRelated i j s z v l z' v' l' := by
  constructor
  · intro h
    have e : s = s' := congrArg (fun a => (A.proj (A.lineCore.proj a)).1) h
    subst s'
    exact ⟨rfl,(A.lineVector_eq_iff i j s hi hj z z' hv hv' l l').mp h⟩
  · rintro ⟨rfl,h⟩
    exact (A.lineVector_eq_iff i j s hi hj z z' hv hv' l l').mpr h

theorem lineVector_change (i j s : S) (hi : s ∈ A.U i) (hj : s ∈ A.U j)
    {c t : ℂ} (hc : c ∈ Square.lattice) (ht : t ≠ 0)
    (z : ℂ) {v : F} (hv : v ≠ 0) (l : ℂ) :
    A.lineVector j s (z+c) (t • A.change i j c s z v) (t * Factors.theta c z * l) =
      A.lineVector i s z v l := by
  have hn : A.change i j c s z v ≠ 0 := by
    intro h
    have e := A.comp i j i s hi hj hi c hc _ (Square.lattice.neg_mem hc) z v
    rw [h,map_zero,add_neg_cancel,A.identity i s hi] at e
    exact hv e.symm
  exact ((A.lineVector_eq_iff i j s hi hj z _ hv (smul_ne_zero ht hn) l _).mpr
    ⟨c,hc,t,ht,rfl,rfl,rfl⟩).symm

theorem lineVector_surjective (a : A.lineCore.TotalSpace) :
    ∃ (i s : S) (z : ℂ) (v : F) (l : ℂ),
      s ∈ A.U i ∧ v ≠ 0 ∧ A.lineVector i s z v l = a := by
  rcases a with ⟨y,b⟩
  obtain ⟨i,s,z,v,hi,hv,rfl⟩ := A.project_surjective y
  obtain ⟨l,rfl⟩ := (A.lineFrame_bijective i s hi z hv).2 b
  exact ⟨i,s,z,v,l,hi,hv,rfl⟩

local notation "K" => 𝓘(ℂ,M)
local notation "V" => (ModelWithCorners.prod B 𝓘(ℂ,F))
local notation "W" => (ModelWithCorners.prod V J)

/-- Joint holomorphicity in s, z, the vector and the value of the covector. -/
theorem lineVector_hol (i s : S) (hi : s ∈ A.U i) (z : ℂ)
    {v : F} (hv : v ≠ 0) (l : ℂ) :
    ContMDiffAt W (ModelWithCorners.prod K J) ∞ (fun a : ((S × ℂ) × F) × ℂ =>
      A.lineVector i a.1.1.1 a.1.1.2 a.1.2 a.2) (((s,z),v),l) := by
  let x := (((s,z),v),l)
  let g := fun a : ((S × ℂ) × F) × ℂ => A.project i a.1.1.1 a.1.1.2 a.1.2
  let f := fun a : ((S × ℂ) × F) × ℂ => A.lineVector i a.1.1.1 a.1.1.2 a.1.2 a.2
  obtain ⟨p,hp⟩ := A.lineDomain_cover (A.project i s z v)
  let e := A.lineCore.localTriv p
  have h₀ : f x ∈ e.source := hp
  let : MemTrivializationAtlas e := ⟨p,rfl⟩
  have h₁ : ContMDiffAt W V ∞ Prod.fst x := contMDiffAt_fst
  have h₂ : ContMDiffAt W J ∞ Prod.snd x := contMDiffAt_snd
  have hg : ContMDiffAt W K ∞ g x :=
    ContMDiffAt.comp (f := Prod.fst) (g := fun a : (S × ℂ) × F =>
      A.project i a.1.1 a.1.2 a.2) x (A.project_hol_of_le le_rfl i s hi z hv) h₁
  have hh := ((A.lineCoeff_hol hi hv hp).comp x h₁).mul h₂
  change ContMDiffAt W (ModelWithCorners.prod K J) ∞ f x
  apply (e.contMDiffAt_iff h₀).mpr
  refine ⟨hg,?_⟩
  apply hh.congr_of_eventuallyEq
  filter_upwards [h₁.fst.fst.continuousAt.eventually ((A.isOpen i).eventually_mem hi),
    h₁.snd.continuousAt.eventually ((isOpen_ne_fun continuous_id continuous_const).eventually_mem hv),
    hg.continuousAt.eventually ((A.lineDomain_open p).eventually_mem hp)] with a ha hv' hy
  exact congrArg Prod.snd (A.read_lineVector i a.1.1.1 ha a.1.1.2 hv' hy a.2)

end Atlas
end NonlinearBKNMorphism.Polarized.Jumping.Ruled

