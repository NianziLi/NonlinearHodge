import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianFamily
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianVertical
import NonlinearBKNMorphism.Geometry.Correspondence.FrameGenerators

/-!
# Pullback of local sections of the direct image

The target chart of the local section can be any member of a saturated
family. This allows the pullback chart to choose its own center and index.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.Cartesian

open Graphs Sections Graphs.ComplexCoordinates
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators

universe u v w z a

variable {B V D : Type u} {X : Type v} {S : Type w} {Y : Type z} {M : Type a}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace D M] [IsManifold 𝓘(ℂ,D) 1 M]
  (P : ComplexFiberBundleOver B V X S Y) (p : M → S)
  (hp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,B) ∞ p)
  (H : RealConnection B V P.f)

local instance sectionPullRank : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
local instance sectionPullBase : IsManifold 𝓘(ℝ,D) ∞ M := Graphs.realBaseSmooth D M

local notation "C" => Cartesian p P.f
local notation "Q" => bundle P p hp

open Graphs.Hamiltonian

set_option maxHeartbeats 1800000


open NonlinearBKNMorphism.Linearization.Curved NzLean.DifferentialGeometry.Lemma232

open PullFamily Filter

local notation "F" => D × V
local notation "E" => B × V

local notation "IF" => 𝓘(ℝ,D × V)
local notation "IE" => 𝓘(ℝ,B × V)

open TopologicalSpace
open private HolomorphicAxes.coord HolomorphicAxes.coord_diff from
  NonlinearBKNMorphism.Geometry.HarmonicMetric.AxisAnti

/-- The coordinate argument of frameRead_hol at an arbitrary
representative of the given point in the chosen family. -/
private theorem section_read {x : X} {O : Opens E} {ι : Type*}
    (q : AdaptedCoordinates (P := P) H x O ι) (i : ι) {t : E} (ht : t ∈ O)
    (he : q.charts.p i t = x) (R : (y : X) → P.T10 y)
    (hs : SmoothComplexAt B V (fun y => (R y).val) x)
    (hh : P.FiberwiseHolomorphicAt R x) :
    DifferentiableAt ℂ (fun z =>
      let y := q.charts.p i (t.1,z)
      (realD E E (q.charts.p i).symm y (vr (R y).val)).2) t.2 := by
  let r := fun y => vr (R y).val
  let g := fun a => (HolomorphicAxes.coord q.charts i r a).2
  have hr : SmoothTangentAt B V r (q.charts.p i t) := by
    rw [he]
    exact hs.1
  have hd : DifferentiableAt ℝ g t :=
    (HolomorphicAxes.coord_diff q.charts i ht hr).snd
  have hmem := q.product_mem i ht
  have hread : ∀ᶠ y in 𝓝 (q.charts.p i t),
      readCoord (fiberComponentD B V (q.productChart i).g y) (R y).val =
        g ((q.productChart i).c y) := by
    filter_upwards [(q.productChart i).c.open_source.mem_nhds hmem] with y hy
    have h : readCoord (fiberComponentD B V (q.productChart i).g y) (R y).val =
        fiberComponentD B V (q.productChart i).g y (r y) := by
      unfold r
      obtain ⟨v,hv⟩ := (R y).property
      rw [hv]
      exact (q.productChart i).coordinate_graph hy v
    rw [h]
    have h₁ := q.read_snd i hy.1 (r y)
    unfold g HolomorphicAxes.coord
    change _ = (realD E E (q.charts.p i).symm (q.charts.p i ((q.charts.p i).symm y))
      (r (q.charts.p i ((q.charts.p i).symm y)))).2
    rw [(q.charts.p i).right_inv hy.1]
    exact h₁
  have hd' : DifferentiableAt ℝ g ((q.productChart i).c (q.charts.p i t)) := by
    rw [q.product_read i ht]
    exact hd
  have hb : P.FiberwiseHolomorphicAt R (q.charts.p i t) := by
    rwa [he]
  have h := (q.productChart i).relative_of_bracket hmem hd' hread hb
  rw [q.product_read i ht] at h
  exact h.fiber

private theorem section_smooth (t : C) (b : (x : X) → P.T10 x)
    (hb : SmoothComplexAt B V (fun y => (b y).val) t.val.2) :
    letI := atlas P p hp
    letI := manifold P p hp
    SmoothComplexAt D V (fun y => ((vertical10 P p hp y).symm (b y.val.2)).val) t := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  let R (y : C) := (vertical10 P p hp y).symm (b y.val.2)
  let A (y : C) := realVertical Q y (R y)
  have h (y : C) : fiberEquiv P p hp y (A y) = realVertical P y.val.2 (b y.val.2) :=
    (vertical10_real P p hp y (R y)).symm.trans
      (congrArg (realVertical P y.val.2) ((vertical10 P p hp y).apply_symm_apply _))
  have hr : SmoothTangentAt D V (fun y => (A y).val) t := by
    rw [ConnectionFields.section_iff]
    apply (vertical_iff P p hp (L := F) (fun y : C => y) t A contMDiffAt_id).mpr
    have h₀ := (ConnectionFields.section_iff
      (fun y => (realVertical P y (b y)).val) t.val.2).mp hb.1
    apply (h₀.comp t ((smooth P p hp).right t)).congr_of_eventuallyEq
    filter_upwards with y
    exact congrArg (fun v => (⟨y.val.2,v⟩ : TangentBundle IE X))
      (congrArg Subtype.val (h y))
  refine ⟨hr,?_⟩
  have hi := (Q).smooth_J A t hr
  have eq (y : C) : vi (R y).val = -((Q).J y (A y)).val := by
    rw [show (Q).J y (A y) = _ from (realVertical_I Q y (R y)).symm]
    change _ = -vr (Complex.I • (R y).val)
    rw [vr_smul,Complex.I_re,Complex.I_im,zero_smul,one_smul,zero_sub,neg_neg]
  apply hi.neg.congr_of_eventuallyEq
  filter_upwards with y
  exact (congrArg (chartD D V t y) (eq y)).trans (map_neg _ _)

include H

private theorem section_hol [PreconnectedSpace Y] (t : C) (b : (x : X) → P.T10 x)
    (hs : SmoothComplexAt B V (fun y => (b y).val) t.val.2)
    (hh : P.FiberwiseHolomorphicAt b t.val.2) :
    letI := atlas P p hp
    letI := manifold P p hp
    (Q).FiberwiseHolomorphicAt (fun y => (vertical10 P p hp y).symm (b y.val.2)) t := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  obtain ⟨O,ι,⟨c⟩⟩ := adapted_of_bundle P H
  let q := c t.val.2
  let d := PullFamily.adapted P p hp t q
  let i : ι t.val.2 := d.index
  let a := d.point
  let w := param P p t a
  let R : (y : C) → D → (Q).T10 y :=
    fun y _ => (vertical10 P p hp y).symm (b y.val.2)
  have hw : w ∈ O t.val.2 := (show a ∈ region (D := D) P p t (O t.val.2) from d.mem).2.2
  have he : q.charts.p i w = t.val.2 := by
    have h₀ : write (D := D) P p t q i a = t := d.at_center
    exact (congrArg Prod.snd (write_val (D := D) P p t q i d.mem)).symm.trans
      (congrArg (fun y : C => y.val.2) h₀)
  have hn : Tendsto (fun z => (a.1,z)) (𝓝 a.2) (𝓝 a) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  have hr : DifferentiableAt ℂ (d.fiberReading R 0) a.2 := by
    apply (section_read P H q i hw he b hs hh).congr_of_eventuallyEq
    filter_upwards [hn.eventually ((regionOpens P p t hp (O t.val.2)).isOpen.eventually_mem
      d.mem)] with z hz
    let r : F := (a.1,z)
    have h₀ : r ∈ region (D := D) P p t (O t.val.2) := hz
    let y := write (D := D) P p t q i r
    have h₁ : y ∈ imageRegion (D := D) P p t q i := (PullFamily.chart P p t q hp i).map_source h₀
    let u := realVertical Q y (R y 0)
    change (realD F F (readBack (D := D) P p t q i) y u.val).2 = _
    refine (read_derivative P p hp t q i h₁ u.val).trans ?_
    have h₂ : y.val.2 = q.charts.p i (param P p t r) := congrArg Prod.snd
      (write_val (D := D) P p t q i h₀)
    have hu : realD F E (forget p P.f) y u.val = (realVertical P y.val.2 (b y.val.2)).val :=
      congrArg Subtype.val ((vertical10_real P p hp y (R y 0)).symm.trans
        (congrArg (realVertical P y.val.2) ((vertical10 P p hp y).apply_symm_apply _)))
    rw [hu,h₂]
    rfl
  apply d.class_bracket (section_smooth P p hp t b hs) (u := 0) (v := 0)
    hr (hr.const_smul Complex.I).neg
  filter_upwards [hn.eventually ((regionOpens P p t hp (O t.val.2)).isOpen.eventually_mem
    d.mem)] with z hz
  exact ⟨_,rfl,d.fiberReading_vec R 0 hz⟩

/-- Pullback on the local sections of the relative holomorphic tangent
sheaf. No differential of the base map has to be inverted. -/
theorem pull_section [PreconnectedSpace Y] (U : Opens S) (a : P.OnPreimage U)
    (ha : P.IsSection U a) :
    letI := atlas P p hp
    letI := manifold P p hp
    (Q).IsSection (⟨p ⁻¹' U, U.isOpen.preimage hp.continuous⟩ : Opens M)
      (fun t ht => (vertical10 P p hp t).symm (a t.val.2
        (show P.f t.val.2 ∈ U from t.property ▸ (show p t.val.1 ∈ U from ht)))) := by
  let _ := atlas P p hp
  let _ := manifold P p hp
  intro t ht
  have hx : P.f t.val.2 ∈ U := t.property ▸ (show p t.val.1 ∈ U from ht)
  obtain ⟨b,hs,hh,O,ho,hxO,hb⟩ := ha _ hx
  refine ⟨fun y => (vertical10 P p hp y).symm (b y.val.2),section_smooth P p hp t b hs,
    section_hol P p hp H t b hs hh,(forget p P.f) ⁻¹' O,
    ho.preimage (smooth P p hp).right.continuous,hxO,?_⟩
  intro y hy h
  exact congrArg (vertical10 P p hp y).symm (hb y.val.2 hy _)

end NonlinearBKNMorphism.Subfibrations.Cartesian