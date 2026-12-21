import NonlinearBKNMorphism.Algebra.LieAlgebras.SemisimpleCompactRealForm
import NonlinearBKNMorphism.Algebra.LieAlgebras.NegativeKillingFormCompactness
import NonlinearBKNMorphism.Algebra.LieTheory.PolarHomotopyLift
import NonlinearBKNMorphism.Algebra.LieTheory.PolarSubgroupCoordinates

/-!
Li–Sheng, Nonlinear Riemann–Hilbert correspondence, Associated bundles,
Definition 2.34, source line 1051.

For a prescribed compact real form we take the inverse image of the
unitary automorphisms under the adjoint covering. The lifted polar
homotopy gives connectedness and the retraction. The real Lie group
atlas identifies the differential of inclusion with the real form, so
the negative Killing form compactness theorem applies. The product
conclusion includes arbitrary finite central subgroups.
-/

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
open NonlinearHodge.PaperGeometry
open NzLean.Algebra.SemisimpleAdjointCovering
open NzLean.Algebra.CompactFormPolarRetraction
open NzLean.Algebra.RealFormDifferentialExtension
open NzLean.Algebra.NegativeKillingFormCompactness
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Algebra.LieGroups.CompactIntegration

private theorem uniqueSplit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (V : Submodule ℝ E)
    (hs : ∀ z : E, ∃ x ∈ V, ∃ y ∈ V, z = x + Complex.I • y)
    (hd : ∀ x ∈ V, Complex.I • x ∈ V → x = 0) :
    ∀ z : E, ∃! p : V × V, z = p.1.val + Complex.I • p.2.val := by
  intro z
  obtain ⟨x,hx,y,hy,h⟩ := hs z
  refine ⟨(⟨x,hx⟩,⟨y,hy⟩),h,?_⟩
  intro p hp
  have eq : Complex.I • (p.2.val - y) = x - p.1.val := by
    rw [smul_sub,sub_eq_sub_iff_add_eq_add,add_comm (Complex.I • p.2.val)]
    exact hp.symm.trans h
  have hy' : p.2.val = y := by
    apply sub_eq_zero.mp
    apply hd _ (V.sub_mem p.2.property hy)
    rw [eq]
    exact V.sub_mem hx p.1.property
  have hx' : p.1.val = x := by
    rw [hy'] at hp
    exact add_right_cancel (hp.symm.trans h)
  exact Prod.ext (Subtype.ext hx') (Subtype.ext hy')

private theorem subgroupOfUnits {G A : Type*} [Group G] [Monoid A]
    (F : G →* A) (K : Set A)
    (h : ∃ L : Subgroup Aˣ, ∀ a : A, a ∈ K ↔ ∃ g ∈ L, (g : A) = a) :
    ∃ P : Subgroup G, ∀ g, g ∈ P ↔ F g ∈ K := by
  obtain ⟨L,hL⟩ := h
  let f : G →* Aˣ :=
    { toFun := fun g => ⟨F g,F (g⁻¹),by rw [← map_mul,mul_inv_cancel,map_one],
        by rw [← map_mul,inv_mul_cancel,map_one]⟩
      map_one' := Units.ext (map_one F)
      map_mul' := fun x y => Units.ext (map_mul F x y) }
  refine ⟨L.comap f,?_⟩
  intro g
  rw [hL]
  constructor
  · exact fun hg => ⟨f g,hg,rfl⟩
  · rintro ⟨v,hv,he⟩
    have eq : v = f g := Units.ext he
    change f g ∈ L
    rw [← eq]
    exact hv

/-- The subgroup carries its subspace topology. Its real Lie algebra is
identified with `V` by the differential of the inclusion. -/
def CompactRealization (G : ComplexManifold) [Group G.carrier]
    (B : G.model →L[ℂ] Op G.model) (V : Submodule ℝ G.model)
    (P : Subgroup G.carrier) : Prop :=
  CompactSpace P ∧ ConnectedSpace P ∧ RealizesForm B V P ∧
    Subgroup.center G.carrier ≤ P ∧ RetractsWithTori P

private theorem groupTopology (G : ComplexManifold) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] : IsTopologicalGroup G.carrier := by
  exact { continuous_mul := (contMDiff_mul (I := 𝓘(ℂ,G.model)) (n := ⊤)).continuous
          continuous_inv := (contMDiff_inv (I := 𝓘(ℂ,G.model)) (n := ⊤)).continuous }

/-- Every connected complex semisimple Lie group has a compact connected
real form subgroup. Every prescribed compact real form occurs, with the
center and all finite central subgroups of the torus products contained
in the corresponding strong deformation retracts. -/
theorem compactFormProductRetraction (G : ComplexManifold) [Group G.carrier]
    [LieGroup 𝓘(ℂ,G.model) ⊤ G.carrier] [ConnectedSpace G.carrier]
    (ss : SemisimpleAtIdentity G) :
    letI := groupTopology G
    letI : LieGroup 𝓘(ℂ,G.model) ∞ G.carrier := inferInstance
    letI : CompleteSpace G.model := FiniteDimensional.completeSpace ℂ G.model
    ∃ B : G.model →L[ℂ] Op G.model,
      (∀ x y : GroupLieAlgebra 𝓘(ℂ,G.model) G.carrier,
        B x y = (⁅x,y⁆ : GroupLieAlgebra 𝓘(ℂ,G.model) G.carrier)) ∧
      (∃ (V : Submodule ℝ G.model) (P : Subgroup G.carrier),
        RealForm B V ∧ CompactRealization G B V P) ∧
      ∀ V : Submodule ℝ G.model, RealForm B V →
        ∃ P : Subgroup G.carrier, CompactRealization G B V P := by
  letI := groupTopology G
  letI : LieGroup 𝓘(ℂ,G.model) ∞ G.carrier := inferInstance
  letI : CompleteSpace G.model := FiniteDimensional.completeSpace ℂ G.model
  letI : FiniteDimensional ℝ G.model := FiniteDimensional.trans ℝ ℂ G.model
  let S := GroupLieAlgebra 𝓘(ℂ,G.model) G.carrier
  letI : FiniteDimensional ℂ S := inferInstanceAs (FiniteDimensional ℂ G.model)
  letI : LieAlgebra.IsSemisimple ℂ S := ss
  obtain ⟨F,B,hF,hB,hf,hd,hr,_,hs,hcenter,hi,_,_,hcomm⟩ := adjointCovering G ss
  obtain ⟨B',hB',polar⟩ := polarRetractionOfCompactRealForm G ss
  have beq : B' = B := by
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro y
    exact (hB' x y).trans (hB x y).symm
  subst B'
  have traceEq (x y : G.model) :
      kForm B x y = LieModule.traceForm ℂ S S (x : S) (y : S) := by
    change LinearMap.trace ℂ S (B x * B y).toLinearMap =
      LinearMap.trace ℂ S (LieModule.toEnd ℂ S S (x : S) * LieModule.toEnd ℂ S S (y : S))
    apply congrArg (LinearMap.trace ℂ S)
    apply LinearMap.ext
    intro z
    exact (hB x (B y z)).trans
      (congrArg (LieModule.toEnd ℂ S S x) (hB y z))
  have existsForm : ∃ V : Submodule ℝ G.model, RealForm B V := by
    obtain ⟨U,hsum,hdis,hreal,hneg⟩ :=
      NzLean.Algebra.SemisimpleCompactRealForm.existsCompactRealForm S
    -- Recover the restriction of scalars carried by the subalgebra witness.
    let realScalars (a : LieAlgebra ℝ S) :=
      letI : LieAlgebra ℝ S := a
      fun _ : LieSubalgebra ℝ S => a
    letI : LieAlgebra ℝ S := realScalars _ U
    let M : Set G.model := (U : Set S)
    let V : Submodule ℝ G.model :=
      { carrier := M
        zero_mem' := U.zero_mem
        add_mem' := by
          intro x y hx hy
          exact U.add_mem hx hy
        smul_mem' := by
          intro r x hx
          have h : (algebraMap ℝ ℂ r) • x ∈ M := U.smul_mem r hx
          rw [IsScalarTower.algebraMap_smul] at h
          exact h }
    refine ⟨V,?_,uniqueSplit V hsum hdis,?_,?_⟩
    · intro x hx y hy
      rw [hB x y]
      exact U.lie_mem hx hy
    · intro x hx y hy
      rw [traceEq]
      exact hreal x hx y hy
    · intro x hx hn
      rw [traceEq]
      exact hneg x hx hn
  have build (V : Submodule ℝ G.model) (hv : RealForm B V) :
      ∃ P : Subgroup G.carrier, CompactRealization G B V P := by
    obtain ⟨_,H,hpol⟩ := polar V hv
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hK,ht,hR⟩ := hpol
    let K := unitaryPart B H
    obtain ⟨P,hP⟩ := subgroupOfUnits F K hK.2.2.1
    have hz : Subgroup.center G.carrier ≤ P := by
      intro g hg
      apply (hP g).mpr
      rw [(hcenter g).mpr hg,← map_one F]
      exact (hP 1).mp P.one_mem
    obtain ⟨hconn,hret⟩ := liftPolarWithTori F (identityAut B) K hr hs P hP hz hR
    have hreal : RealizesForm B V P :=
      realizePolarSubgroup F B hF hf hd hi hcomm V (identityAut B) K hs hK ht P hP
    refine ⟨P,?_,hconn,hreal,hz,hret⟩
    obtain ⟨a,hLie,_,_,hbr⟩ := hreal
    letI : ChartedSpace V P := a
    letI : LieGroup 𝓘(ℝ,V) ∞ P := hLie
    letI : ConnectedSpace P := hconn
    let j : V →ₛₗ[algebraMap ℝ ℂ] S :=
      { toFun := fun x => x.val
        map_add' := fun _ _ => rfl
        map_smul' := by
          intro r x
          change r • (x.val : G.model) = (algebraMap ℝ ℂ r) • x.val
          exact (IsScalarTower.algebraMap_smul ℂ r x.val).symm }
    have hj (x y : V) : j (tangentBracket ℝ V P x y) = ⁅j x,j y⁆ :=
      (hbr x y).trans (hB x.val y.val)
    have bij : Function.Bijective (fun p : V × V => j p.1 + Complex.I • j p.2) := by
      constructor
      · intro p q he
        exact (hv.direct (p.1.val + Complex.I • p.2.val)).unique rfl he
      · intro z
        obtain ⟨p,hp,_⟩ := hv.direct z
        exact ⟨p,hp.symm⟩
    have realPair (x y : V) : (LieModule.traceForm ℂ S S (j x) (j y)).im = 0 := by
      have he : kForm B x.val y.val = LieModule.traceForm ℂ S S (j x) (j y) :=
        traceEq x.val y.val
      rw [← he]
      exact hv.realPair _ x.property _ y.property
    have negative (x : V) (hx : x ≠ 0) :
        (LieModule.traceForm ℂ S S (j x) (j x)).re < 0 := by
      have he : kForm B x.val x.val = LieModule.traceForm ℂ S S (j x) (j x) :=
        traceEq x.val x.val
      rw [← he]
      exact hv.negative _ x.property (fun h => hx (Subtype.ext h))
    exact ((compact_of_negative_killing V P).2 S j hj bij realPair negative).2.2
  obtain ⟨V,hV⟩ := existsForm
  obtain ⟨P,hP⟩ := build V hV
  exact ⟨B,hB,⟨V,P,hV,hP⟩,build⟩

end ComplexFiberBundle.Algebra.LieGroups.CompactIntegration
end