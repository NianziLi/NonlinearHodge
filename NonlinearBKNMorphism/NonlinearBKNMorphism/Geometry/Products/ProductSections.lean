import NonlinearBKNMorphism.Geometry.Products.ProductFamily
import NonlinearBKNMorphism.Geometry.Products.ProductVertical
import NonlinearBKNMorphism.Geometry.Subfibrations.CartesianSections

/-! # Local sections of the relative tangent on a fiber product -/

open scoped Manifold ContDiff Topology
open Filter
open NonlinearBKNMorphism.Subfibrations
open NonlinearBKNMorphism.Graphs.ComplexCoordinates
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Graphs

namespace NonlinearBKNMorphism.Products

noncomputable section

universe u v v' w z z'

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℝ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (B × W) Z] [IsManifold 𝓘(ℝ, B × W) ∞ Z]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [ChartedSpace W U] [IsManifold 𝓘(ℝ, W) ∞ U]
  (P : ComplexFiberBundleOver B V X S Y)
  (Q : ComplexFiberBundleOver B W Z S U)

attribute [local instance] productComplexBaseSmooth
attribute [local instance low] chartsProdFiber smoothProdFiber

open NonlinearBKNMorphism.Sections
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.DolbeaultOperators

local instance productSectionRank : FiniteDimensional ℝ B := FiniteDimensional.trans ℝ ℂ B

local notation "E" => B × V × W

local notation "R" => FiberProduct P Q
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open NonlinearBKNMorphism.Graphs.Hamiltonian

set_option maxHeartbeats 1500000

open SmoothMorphism

variable (H : RealConnection B V P.f) (G : RealConnection B W Q.f)

local notation "T" => productBundle P Q

open ProductFamily TopologicalSpace
open private Cartesian.section_read from NonlinearBKNMorphism.Geometry.Subfibrations.CartesianSections

local notation "IX" => 𝓘(ℝ,B × V)
local notation "IZ" => 𝓘(ℝ,B × W)
local notation "IR" => 𝓘(ℝ,E)
local notation "π₁" => «over» P.f Q.f
local notation "π₂" => forget P.f Q.f

theorem section_zero (O : Opens S) :
    P.IsSection O (fun _ _ => 0) := by
  intro x hx
  refine ⟨fun _ => 0,?_,?_,Set.univ,isOpen_univ,Set.mem_univ _,fun _ _ _ => rfl⟩
  · constructor <;> unfold SmoothTangentAt <;>
      apply contMDiffAt_const (c := (0 : B × V)) |>.congr_of_eventuallyEq <;>
      exact Filter.Eventually.of_forall fun y => map_zero _
  · intro b _
    refine ⟨0,?_⟩
    intro f _
    have h (z : X) (f : X → ℂ) : tangentAction B V z 0 f = 0 := by
      change (scalarD B V f z 0 + Complex.I * scalarD B V f z 0) / 2 = 0
      rw [map_zero,mul_zero,add_zero,zero_div]
    have e : fieldAction B V (fun _ => 0) f = fun _ => 0 := funext fun z => h z f
    change tangentAction B V x 0 f =
      tangentAction B V x (b x).val (fieldAction B V (fun _ => 0) f) -
        tangentAction B V x 0 _
    rw [h,h,e,sub_zero]
    have hz (v : RealT B V x) : scalarD B V (fun _ => 0) x v = 0 :=
      DFunLike.congr_fun (mfderiv_const (I := IX) (I' := 𝓘(ℝ,ℂ)) (x := x) (c := 0)) v
    rw [tangentAction,hz,hz,mul_zero,add_zero,zero_div]

variable (a : (x : X) → P.T10 x) (b : (z : Z) → Q.T10 z)

def join10 (t : R) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    (T).T10 t := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  exact (verticalPair10 P Q t).symm (a t.val.1,b t.val.2)

theorem join10_smooth (t : R)
    (ha : SmoothComplexAt B V (fun x => (a x).val) t.val.1)
    (hb : SmoothComplexAt B W (fun z => (b z).val) t.val.2) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    SmoothComplexAt B (V × W) (fun y => (join10 P Q a b y).val) t := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  let A (y : R) := realVertical T y (join10 P Q a b y)
  have e (y : R) := verticalPair10_inverse P Q y (a y.val.1) (b y.val.2)
  have d := product_smooth P Q
  have hr : SmoothTangentAt B (V × W) (fun y => (A y).val) t := by
    rw [ConnectionFields.section_iff]
    apply d.tangent_smooth_at
    · have h := (ConnectionFields.section_iff
        (fun x => (realVertical P x (a x)).val) t.val.1).mp ha.1
      apply (h.comp t (d.left t)).congr_of_eventuallyEq
      filter_upwards with y
      exact congrArg (fun v => (⟨y.val.1,v⟩ : TangentBundle IX X))
        (congrArg (fun p : verticalPair P Q y => p.1.val) (e y))
    · have h := (ConnectionFields.section_iff
        (fun z => (realVertical Q z (b z)).val) t.val.2).mp hb.1
      apply (h.comp t (d.right t)).congr_of_eventuallyEq
      filter_upwards with y
      exact congrArg (fun v => (⟨y.val.2,v⟩ : TangentBundle IZ Z))
        (congrArg (fun p : verticalPair P Q y => p.2.val) (e y))
  refine ⟨hr,?_⟩
  have hi := (T).smooth_J A t hr
  have eq (y : R) : vi (join10 P Q a b y).val = -((T).J y (A y)).val := by
    rw [show (T).J y (A y) = _ from (realVertical_I T y (join10 P Q a b y)).symm]
    change _ = -vr (Complex.I • (join10 P Q a b y).val)
    rw [vr_smul,Complex.I_re,Complex.I_im,zero_smul,one_smul,zero_sub,neg_neg]
  apply hi.neg.congr_of_eventuallyEq
  filter_upwards with y
  exact (congrArg (chartD B (V × W) t y) (eq y)).trans (map_neg _ _)

include H G

theorem join10_hol [PreconnectedSpace Y] [PreconnectedSpace U] (t : R)
    (ha : SmoothComplexAt B V (fun x => (a x).val) t.val.1)
    (hb : SmoothComplexAt B W (fun z => (b z).val) t.val.2)
    (fa : P.FiberwiseHolomorphicAt a t.val.1) (fb : Q.FiberwiseHolomorphicAt b t.val.2) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    (T).FiberwiseHolomorphicAt (join10 P Q a b) t := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  obtain ⟨O,ι,⟨u⟩⟩ := adapted_of_bundle P H
  obtain ⟨N,κ,⟨v⟩⟩ := adapted_of_bundle Q G
  let c := u t.val.1
  let d := v t.val.2
  let q := ProductFamily.adapted P Q t c d
  let i : ι t.val.1 × κ t.val.2 := q.index
  let w := q.point
  have hw : w ∈ region (O t.val.1) (N t.val.2) := q.mem
  have he : write P Q t c d i w = t := q.at_center
  have e := (write_val P Q t c d i hw).symm.trans (congrArg Subtype.val he)
  have h₁ := Cartesian.section_read P H c i.1 hw.1 (congrArg Prod.fst e) a ha fa
  have h₂ := Cartesian.section_read Q G d i.2 hw.2 (congrArg Prod.snd e) b hb fb
  let A := fun y : R => fun _ : B => join10 P Q a b y
  have hn : Tendsto (fun z => (w.1,z)) (𝓝 w.2) (𝓝 w) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  have hs : DifferentiableAt ℂ (q.fiberReading A 0) w.2 := by
    apply ((h₁.comp w.2 differentiableAt_fst).prodMk
      (h₂.comp w.2 differentiableAt_snd)).congr_of_eventuallyEq
    filter_upwards [hn.eventually ((region (O t.val.1) (N t.val.2)).isOpen.eventually_mem hw)]
      with z hz
    let r : E := (w.1,z)
    let y := write P Q t c d i r
    have h₀ : y ∈ imageRegion P Q t c d i := (ProductFamily.chart P Q t c d i).map_source hz
    let l := realVertical T y (A y 0)
    change (realD E E (readBack P Q t c d i) y l.val).2 = _
    refine (read_derivative P Q t c d i h₀ l.val).trans ?_
    have hp := verticalPair10_inverse P Q y (a y.val.1) (b y.val.2)
    have hL : realD E (B × V) π₁ y l.val = (realVertical P y.val.1 (a y.val.1)).val :=
      congrArg (fun p : verticalPair P Q y => p.1.val) hp
    have hR : realD E (B × W) π₂ y l.val = (realVertical Q y.val.2 (b y.val.2)).val :=
      congrArg (fun p : verticalPair P Q y => p.2.val) hp
    have h₃ : y.val = _ := write_val P Q t c d i hz
    rw [hL,hR,h₃]
    rfl
  apply q.class_bracket (join10_smooth P Q a b t ha hb) (u := 0) (v := 0)
    hs (hs.const_smul Complex.I).neg
  filter_upwards [hn.eventually ((region (O t.val.1) (N t.val.2)).isOpen.eventually_mem hw)]
    with z hz
  exact ⟨_,rfl,q.fiberReading_vec A 0 hz⟩

theorem join_section [PreconnectedSpace Y] [PreconnectedSpace U] (O : Opens S)
    (u : P.OnPreimage O) (v : Q.OnPreimage O)
    (hu : P.IsSection O u) (hv : Q.IsSection O v) :
    letI := fiberAtlas (smoothPair P Q)
    letI := smooth_product P Q
    (T).IsSection O (fun t ht => (verticalPair10 P Q t).symm
      (u t.val.1 ht,v t.val.2 (t.property ▸ (show P.f t.val.1 ∈ O from ht)))) := by
  let _ := fiberAtlas (smoothPair P Q)
  let _ := smooth_product P Q
  intro t ht
  have hx : P.f t.val.1 ∈ O := ht
  obtain ⟨a,ha,fa,J,hJ,hxJ,eu⟩ := hu t.val.1 hx
  obtain ⟨b,hb,fb,K,hK,hzK,ev⟩ := hv t.val.2 (t.property ▸ hx)
  let d := product_smooth P Q
  refine ⟨join10 P Q a b,join10_smooth P Q a b t ha hb,
    join10_hol P Q H G a b t ha hb fa fb,(π₁ ⁻¹' J) ∩ (π₂ ⁻¹' K),
    (hJ.preimage d.left.continuous).inter (hK.preimage d.right.continuous),
    ⟨hxJ,hzK⟩,?_⟩
  intro y hy h
  exact congrArg (verticalPair10 P Q y).symm
    (Prod.ext (eu _ hy.1 _) (ev _ hy.2 _))

end
end NonlinearBKNMorphism.Products
