import NonlinearBKNMorphism.Geometry.ComplexBundles.VerticalCoordinateOnQuotient

noncomputable section

open Filter Set
open scoped Manifold ContDiff Topology BigOperators

namespace ComplexFiberBundle.Geometry.ComplexBundles

open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open QuotientCoordinates

namespace Trivialization

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/- Li–Sheng, arXiv:2602.13838v3, §2, eq:quot_exact_seq near line 434.
This is the local product decomposition used for Lemma 2.4. The inverse
product differential supplies the horizontal summand. The vertical
coordinate is obtained by removing that summand and passing to the
quotient by the antiholomorphic vertical tangent space. -/

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  (P : ComplexFiberBundleOver B V X S Y)

/-- The class of the complexified horizontal lift. -/
def productHorizontalClass (e : OpenPartialHomeomorph X (S × Y)) (x : X) :
    CVec B →ₗ[ℂ] QuotientFiber P x :=
  (barred (P.T10 x)).mkQ.comp (h (B := B) (V := V) e x)

/-- Restriction of the horizontal class to the conjugate base tangent space. -/
def productLocalDbar (e : OpenPartialHomeomorph X (S × Y)) : MapFamily P :=
  fun x => (productHorizontalClass P e x).comp (antiSpace B).subtype

/-- In adapted frames the horizontal class of a base column is the class
of any lifted column minus the inclusion of its vertical coordinate. -/
private theorem smoothHorizontalClassCoordinates
    (e : OpenPartialHomeomorph X (S × Y))
    (r : (y : X) → QuotientFiber P y →ₗ[ℂ] P.T10 y)
    (reconstruct : ∀ y ∈ e.source, ∀ a : QuotientFiber P y,
      productHorizontalClass P e y (baseProjection P y a) +
        verticalInclusion P y (r y a) = a)
    (A C : QuotientCoordinates.Patch P) {x : X}
    (hx : x ∈ e.source) (ha : x ∈ A.dom) (hc : x ∈ C.dom)
    (hr : JointAt 𝓘(ℝ, B × V) (fun y => (decode (C.kMap y)).comp
      ((r y).comp (A.eMap y))) x)
    (p : Column A.n × Column A.n) :
    SmoothValueAt 𝓘(ℝ, B × V) (fun y => decode (C.eMap y)
      (productHorizontalClass P e y (A.sMap y p))) x := by
  letI : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  have hE : SmoothValueAt 𝓘(ℝ, B × V)
      (fun y => decode (C.eMap y) (A.eMap y (0, p))) x :=
    jointAt_iff.mp (A.transition_smooth C ha hc) (0, p)
  have hK : SmoothValueAt 𝓘(ℝ, B × V)
      (fun y => decode (C.kMap y) (r y (A.eMap y (0, p)))) x :=
    jointAt_iff.mp hr (0, p)
  have hK0 : SmoothValueAt 𝓘(ℝ, B × V)
      (fun y => (decode (C.kMap y) (r y (A.eMap y (0, p))),
        (0 : Column C.n × Column C.n))) x :=
    smoothPair_iff.mpr ⟨hK, contMDiffAt_const⟩
  apply (hE.sub hK0).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hx, A.openDom.mem_nhds ha,
    C.openDom.mem_nhds hc] with y hy hya hyc
  have hk (k : P.T10 y) :
      decode (C.eMap y) (verticalInclusion P y k) =
        (decode (C.kMap y) k, 0) := by
    have hi := C.inclusion_formula hyc (decode (C.kMap y) k)
    rw [apply_decode (C.kBij hyc)] at hi
    rw [hi, decode_apply (C.eBij hyc)]
  have hd := reconstruct y hy (A.eMap y (0, p))
  rw [A.projection_formula hya] at hd
  change decode (C.eMap y) (productHorizontalClass P e y (A.sMap y p)) =
    decode (C.eMap y) (A.eMap y (0, p)) -
      (decode (C.kMap y) (r y (A.eMap y (0, p))), 0)
  apply eq_sub_iff_add_eq.mpr
  rw [← hk, ← map_add, hd]

/-- The quotient tangent bundle on the source of a smooth trivialization
is the direct sum of the pulled-back complexified base tangent bundle and
the holomorphic vertical tangent bundle. The three joint smoothness tests
are the forward map, its inverse, and the local Dolbeault operator in
independently chosen adapted frames. -/
theorem localQuotientSplitting {W : Set S}
    {e : OpenPartialHomeomorph X (S × Y)}
    (he : SmoothTrivialization (B := B) (V := V) P.f W e) :
    ∃ (r : (x : X) → QuotientFiber P x →ₗ[ℂ] P.T10 x)
      (L : (x : X) → x ∈ e.source →
        QuotientFiber P x ≃ₗ[ℂ] (CVec B × P.T10 x)),
      (∀ (x : X) (hx : x ∈ e.source),
        (∀ a : QuotientFiber P x, L x hx a = (baseProjection P x a, r x a)) ∧
        (∀ k : P.T10 x, L x hx (verticalInclusion P x k) = (0, k)) ∧
        (∀ (p : CVec B) (k : P.T10 x), (L x hx).symm (p, k) =
          productHorizontalClass P e x p + verticalInclusion P x k) ∧
        (∀ u : antiSpace B,
          L x hx (productLocalDbar P e x u) = (u.val, 0) ∧
          baseProjection P x (productLocalDbar P e x u) = u.val)) ∧
      (∀ x ∈ e.source, ∃ A : QuotientCoordinates.Patch P,
        IsOpen (e.source ∩ A.dom) ∧ x ∈ e.source ∩ A.dom) ∧
      ∀ A C : QuotientCoordinates.Patch P, ∀ x ∈ e.source,
        x ∈ A.dom → x ∈ C.dom →
        JointAt 𝓘(ℝ, B × V) (fun y =>
          ((decode (C.sMap y)).comp ((baseProjection P y).comp (A.eMap y))).prod
            ((decode (C.kMap y)).comp ((r y).comp (A.eMap y)))) x ∧
        JointAt 𝓘(ℝ, B × V) (fun y => (decode (C.eMap y)).comp
          (((productHorizontalClass P e y).comp (A.sMap y)).coprod
            ((verticalInclusion P y).comp (A.kMap y)))) x ∧
        JointAt 𝓘(ℝ, B × V) (localMatrix A C (productLocalDbar P e)) x := by
  classical
  letI : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
  obtain ⟨ρ, r, hρ, _, hr, hvalues⟩ := verticalCoordinateOnQuotient P he
  have hqH (x : X) (hx : x ∈ e.source) (p : CVec B) :
      baseProjection P x (productHorizontalClass P e x p) = p := by
    change fiberDifferential P x (h (B := B) (V := V) e x p) = p
    exact (productHorizontalLift P he x hx).2.2.2.2.1 p
  have hqi (x : X) (k : P.T10 x) :
      baseProjection P x (verticalInclusion P x k) = 0 :=
    vertical_zero P x k.val k.property
  have hrH (x : X) (hx : x ∈ e.source) (p : CVec B) :
      r x (productHorizontalClass P e x p) = 0 :=
    (hvalues x hx).2.2 p
  -- The discarded part of the vertical remainder belongs to the barred space.
  have reconstruct (x : X) (hx : x ∈ e.source) (a : QuotientFiber P x) :
      productHorizontalClass P e x (baseProjection P x a) +
        verticalInclusion P x (r x a) = a := by
    obtain ⟨w, rfl⟩ := (barred (P.T10 x)).mkQ_surjective a
    let t := h (B := B) (V := V) e x (fiberDifferential P x w)
    let k := r x ((barred (P.T10 x)).mkQ w)
    have hmem := (hρ x _ _).mp ((hvalues x hx).1 w).symm
    have hz : (barred (P.T10 x)).mkQ (w - t - k.val) = 0 := by
      change w - t - k.val ∈ LinearMap.ker (barred (P.T10 x)).mkQ
      rw [Submodule.ker_mkQ]
      exact hmem
    rw [map_sub, map_sub, sub_eq_zero] at hz
    change (barred (P.T10 x)).mkQ t + (barred (P.T10 x)).mkQ k.val =
      (barred (P.T10 x)).mkQ w
    rw [add_comm, ← hz, sub_add_cancel]
  let L (x : X) (hx : x ∈ e.source) :
      QuotientFiber P x ≃ₗ[ℂ] (CVec B × P.T10 x) :=
    { toLinearMap := (baseProjection P x).prod (r x)
      invFun := fun u => productHorizontalClass P e x u.1 +
        verticalInclusion P x u.2
      left_inv := reconstruct x hx
      right_inv := by
        rintro ⟨p, k⟩
        apply Prod.ext
        · change baseProjection P x (productHorizontalClass P e x p +
            verticalInclusion P x k) = p
          rw [map_add, hqH x hx p, hqi x k, add_zero]
        · change r x (productHorizontalClass P e x p +
            verticalInclusion P x k) = k
          rw [map_add, hrH x hx p, (hvalues x hx).2.1 k, zero_add] }
  refine ⟨r, L, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨fun _ => rfl, ?_, fun _ _ => rfl, ?_⟩
    · intro k
      exact Prod.ext (hqi x k) ((hvalues x hx).2.1 k)
    · intro u
      exact ⟨Prod.ext (hqH x hx u.val) (hrH x hx u.val), hqH x hx u.val⟩
  · intro x hx
    obtain ⟨A, ha⟩ := patches_cover P x
    exact ⟨A, e.open_source.inter A.openDom, ⟨hx, ha⟩⟩
  · intro A C x hx ha hc
    have hR := hr A C x hx ha hc
    have hH := smoothHorizontalClassCoordinates P e r reconstruct A C hx ha hc hR
    refine ⟨?_, ?_, ?_⟩
    · apply jointAt_iff.mpr
      intro v
      change SmoothValueAt 𝓘(ℝ, B × V) (fun y =>
        (decode (C.sMap y) (baseProjection P y (A.eMap y v)),
          decode (C.kMap y) (r y (A.eMap y v)))) x
      exact smoothPair_iff.mpr
        ⟨jointAt_iff.mp (A.projection_smooth C ha hc) v, jointAt_iff.mp hR v⟩
    · apply jointAt_iff.mpr
      rintro ⟨p, k⟩
      have hk : SmoothValueAt 𝓘(ℝ, B × V) (fun y => decode (C.eMap y)
          (verticalInclusion P y (A.kMap y k))) x := by
        have ht := jointAt_iff.mp (A.transition_smooth C ha hc) (k, 0)
        apply ht.congr_of_eventuallyEq
        filter_upwards [A.openDom.mem_nhds ha] with y hy
        change decode (C.eMap y) (verticalInclusion P y (A.kMap y k)) =
          decode (C.eMap y) (A.eMap y (k, 0))
        rw [A.inclusion_formula hy]
      change SmoothValueAt 𝓘(ℝ, B × V) (fun y => decode (C.eMap y)
        (productHorizontalClass P e y (A.sMap y p) +
          verticalInclusion P y (A.kMap y k))) x
      simp only [map_add]
      exact (hH p).add hk
    · apply jointAt_iff.mpr
      intro v
      apply (hH (0, v)).congr_of_eventuallyEq
      filter_upwards [A.openDom.mem_nhds ha] with y hy
      change decode (C.eMap y) (productHorizontalClass P e y (A.uMap y v).val) =
        decode (C.eMap y) (productHorizontalClass P e y (A.sMap y (0, v)))
      rw [A.base_right hy]

end Trivialization
end ComplexFiberBundle.Geometry.ComplexBundles
end