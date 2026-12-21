import NonlinearBKNMorphism.Geometry.Correspondence.RelativeDisplacement
import NonlinearBKNMorphism.Geometry.HarmonicMetric.AxisAnti

/-!
# Intrinsic test for relative holomorphicity of a real connection

The scalar bracket of a smooth representative with a vertical (0,1)
field only uses the restriction of its quotient class to the given
fiber. The lift conditions characterize relative holomorphicity in
any family of adapted coordinates, independently of the connection
used to specify that family.
-/

noncomputable section
namespace NonlinearBKNMorphism.Graphs.Hamiltonian.AdaptedCoordinates

open Coupling Sections LocalField TopologicalSpace Global Filter Set ComplexCoordinates GeometricData
open NonlinearBKNMorphism.Linearization.Curved
open scoped Topology Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232

universe u v w z j

variable {B V F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  {P : ComplexFiberBundleOver B V X S Y}
  {H : RealConnection B V P.f} {U : Opens (B × F)} {ι : Type j} {x : X}
  (q : AdaptedCoordinates (P := P) H x U ι)

local notation "E" => B × V
local notation "G" => B × F
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IG" => 𝓘(ℝ,B × F)
local notation "IB" => 𝓘(ℝ,B)
local notation "IC" => 𝓘(ℂ,B)


open private HolomorphicAxes.bracket_at HolomorphicAxes.anti_coords
  HolomorphicAxes.coord from NonlinearBKNMorphism.Geometry.HarmonicMetric.AxisAnti

set_option maxHeartbeats 900000

theorem center_fiber {z : F} (hz : (q.point.1,z) ∈ U) :
    P.f (q.charts.p q.index (q.point.1,z)) = P.f x := by
  have e := q.adapt q.index q.point q.mem
  rw [q.at_center] at e
  exact (chartAt B (P.f x)).injOn
    (q.region _ (q.charts.covers q.index hz)) (mem_chart_source _ _)
    ((q.adapt q.index _ hz).trans e.symm)

/-- A sufficient criterion on the fiber through x for the bracket of a
smooth representative to stay in the vertical antiholomorphic bundle. -/
theorem class_bracket {L : (y : X) → ComplexTangent B V y}
    (hL : SmoothComplexAt B V L x)
    {u v : B} {f g : F → F} (hf : DifferentiableAt ℂ f q.point.2)
    (hg : DifferentiableAt ℂ g q.point.2)
    (he : ∀ᶠ z in 𝓝 q.point.2,
      let y := q.charts.p q.index (q.point.1,z)
      let C := D E G (q.charts.p q.index).symm y
      ∃ a : ComplexTangent B V y, (P.T01 y).mkQ (L y) = (P.T01 y).mkQ a ∧
        C (vr a) = (u,f z) ∧ C (vi a) = (v,g z)) :
    ∀ Z : (y : X) → P.T01 y, SmoothComplexAt B V (fun y => (Z y).val) x →
      BracketIn B V (fun y => (Z y).val) L x (P.T01 x) := by
  let t := q.point
  let i := q.index
  let R := HolomorphicAxes.coord q.charts i (fun y => vr (L y))
  let J₀ := HolomorphicAxes.coord q.charts i (fun y => vi (L y))
  have h : Tendsto (fun z => (t.1,z)) (𝓝 t.2) (𝓝 t) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  have ha : ∀ᶠ z in 𝓝 t.2, ((R (t.1,z)).1 = u ∧ (J₀ (t.1,z)).1 = v) ∧
      R (t.1,z) + Complex.I • J₀ (t.1,z) = (u,f z) + Complex.I • (v,g z) := by
    filter_upwards [h.eventually (U.isOpen.eventually_mem q.mem),he] with z hz hez
    obtain ⟨a,hc,hr,hi⟩ := hez
    obtain ⟨h₁,h₂⟩ := HolomorphicAxes.anti_coords q i hz _ ((quotient_eq_iff _ _ _).mp hc)
    erw [vr_sub,map_sub,Prod.fst_sub,hr] at h₁
    erw [vi_sub,vr_sub,map_sub,map_sub,hi,hr] at h₂
    have h₃ : (R (t.1,z)).1 = u := sub_eq_zero.mp h₁
    have e : J₀ (t.1,z) = Complex.I • (R (t.1,z) - (u,f z)) + (v,g z) :=
      sub_eq_iff_eq_add.mp h₂
    refine ⟨⟨h₃,?_⟩,?_⟩
    · rw [e,Prod.fst_add,Prod.smul_fst,Prod.fst_sub,h₃,sub_self,smul_zero,zero_add]
    · rw [e,smul_add,smul_smul,Complex.I_mul_I,neg_one_smul]
      abel
  intro Z hZ
  apply HolomorphicAxes.bracket_at q hZ hL (fun y => (Z y).property) ⟨u,v,ha.mono fun _ h => h.1⟩
  exact (((differentiableAt_const u).prodMk hf).add
    (((differentiableAt_const v).prodMk hg).const_smul Complex.I)).congr_of_eventuallyEq
      (ha.mono fun _ h => h.2)

variable {K : RealConnection B V P.f}

theorem lift_center {z : F} (hz : (q.point.1,z) ∈ U) (b : B) :
    let y := q.charts.p q.index (q.point.1,z)
    D E G (q.charts.p q.index).symm y (K.lift y b) =
      (b,(q.charts.push (lifts (P := P) K (P.f x)) b q.index (q.point.1,z)).2) := by
  let y := q.charts.p q.index (q.point.1,z)
  let C := D E G (q.charts.p q.index).symm y
  have hf : P.f y = P.f x := q.center_fiber hz
  have h := push_projection (P := P) K (P.f x) q.charts q.region q.adapt
    q.index _ hz (K.lift y b)
  have e : D E B P.f y (K.lift y b) = b := K.right _ _
  have hv : axisCoord (P.f x) b = axisCoord (P.f x) (C (K.lift y b)).1 := by
    erw [e,hf] at h
    exact h
  have inj : Function.Injective (axisCoord (B := B) (P.f x)) :=
    Function.LeftInverse.injective (g := fun b => baseAxis (P.f x) b (P.f x))
      (center_axis (P.f x))
  apply Prod.ext (inj hv.symm)
  change (C (K.lift y b)).2 =
    (C (K.lift y (baseAxis (P.f x) (axisCoord (P.f x) b) (P.f y)))).2
  rw [hf,center_axis]

section Family

variable {W : X → Opens (B × F)} {J : X → Type j}
  (c : (y : X) → AdaptedCoordinates (P := P) H y (W y) (J y))

/-- Projectable complex combinations of a relatively holomorphic
connection preserve the vertical antiholomorphic distribution. -/
theorem preserves_classes
    (hh : ∀ y, (c y).charts.RelativeHol (lifts (P := P) K (P.f y)))
    {Q : (y : X) → B → RelativeQuotient P y} (r : B → B)
    (he : ∀ y b, (P.T01 y).mkQ (vec (K.lift y b) (K.lift y (r b))) = Q y b) :
    PreservesAnti P Q := by
  intro y a L hL hq
  let d := c y
  let b := a (P.f y)
  let i := d.index
  let t := d.point
  apply d.class_bracket hL (u := b) (v := r b)
    (hh y b i t d.mem) (hh y (r b) i t d.mem)
  have hn : Tendsto (d.charts.p i) (𝓝 t) (𝓝 y) := by
    simpa only [i,t,d.at_center] using (d.charts.forward d.mem d.index).continuousAt.tendsto
  have h : Tendsto (fun z => (t.1,z)) (𝓝 t.2) (𝓝 t) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  filter_upwards [h.eventually (W y |>.isOpen.eventually_mem d.mem),
    h.eventually (hn.eventually hq)] with z hz ez
  let w := d.charts.p i (t.1,z)
  have ec : (P.T01 w).mkQ (L w) = Q w (a (P.f w)) := ez
  rw [show P.f w = P.f y from d.center_fiber hz] at ec
  exact ⟨_,ec.trans (he w b).symm,d.lift_center hz b,d.lift_center hz (r b)⟩

theorem relative_lifts_iff {A : AlmostConnection P} {d : QuotientDbar P}
    (ha : InducesPartial P K A) (he : InducesDbar P K d) :
    (∀ y, (c y).charts.RelativeHol (lifts (P := P) K (P.f y))) ↔
      RelativeLift A ∧ Lifting d := by
  constructor
  · intro h
    exact ⟨preserves_classes c h (fun b => -(Complex.I • b)) ha,
      preserves_classes c h (fun b => Complex.I • b) (fun y b => he y (baseBar b))⟩
  · rintro ⟨hA,hd⟩ y
    exact (c y).relative_lifts hA hd ha he

theorem relative_quotients_iff (K : RealConnection B V P.f) :
    (∀ y, (c y).charts.RelativeHol (lifts (P := P) K (P.f y))) ↔
      RelativeLift (RealConnection.quotientPartial P K) ∧
        Lifting (RealConnection.quotientDbar P K) :=
  relative_lifts_iff c (RealConnection.inducesPartial P K) (RealConnection.inducesDbar P K)

variable {θ : AlmostHiggsField P} {θbar : (x : X) → antiSpace B →ₗ[ℂ] P.T10 x}

theorem shifted_lifts_iff
    (hs : ∀ y a, H.lift y a + realShift P θ θbar y a = K.lift y a)
    (ha : RelativeLift (RealConnection.quotientPartial P H))
    (hd : Lifting (RealConnection.quotientDbar P H)) :
    (RelativeLift (RealConnection.quotientPartial P K) ∧
      Lifting (RealConnection.quotientDbar P K)) ↔
        ∀ y, (c y).charts.RelativeHol (generators θ θbar (P.f y)) := by
  rw [← relative_quotients_iff c K]
  exact forall_congr' fun y => (c y).relative_shift_iff hs ((c y).relative_of_quotients ha hd)

end Family
end NonlinearBKNMorphism.Graphs.Hamiltonian.AdaptedCoordinates
