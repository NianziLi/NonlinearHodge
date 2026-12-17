import ComplexFiberBundle.Geometry.PeriodMaps.CharacterPeriodComparison

/-! Horizontal trivializations on arbitrary open sets. Arbitrary pointwise
bases of the one-dimensional fibers let us record actual horizontal
sections by their nonzero scalars. No regularity of these auxiliary
pointwise bases is required. The transition functions alone determine
the holomorphic structure and the connection d in horizontal frames. -/

noncomputable section
open Filter Set Topology
open scoped Manifold ContDiff unitInterval

namespace ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods

structure FrameCover (Y : Type*) [TopologicalSpace Y] where
  U : Y → Set Y
  weight : Y → Y → UnitsA
  openU : ∀ i, IsOpen (U i)
  mem : ∀ i, i ∈ U i

namespace FrameCover
variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def comap (A : FrameCover Y) (g : Z → Y) (hg : Continuous g) : FrameCover Z where
  U i := g ⁻¹' A.U (g i)
  weight i z := A.weight (g i) (g z)
  openU i := (A.openU (g i)).preimage hg
  mem i := A.mem (g i)

/-- Transition scalars are locally constant in all directions. -/
def absoluteOn (A : FrameCover Y) (W : Set Y) : Prop :=
  ∀ i j y, y ∈ W → y ∈ A.U i → y ∈ A.U j →
    ∀ᶠ z in 𝓝 y, A.weight i z - A.weight j z = A.weight i y - A.weight j y

def absolute (A : FrameCover Y) : Prop :=
  ∀ i j y, y ∈ A.U i → y ∈ A.U j →
    ∀ᶠ z in 𝓝 y, A.weight i z - A.weight j z = A.weight i y - A.weight j y

/-- A flat relative holomorphic atlas. Transition functions locally
come from holomorphic units on the base. -/
def relativeOn (A : FrameCover Y) (p : Y → E) (B : Set E) : Prop :=
  ∀ i j y, p y ∈ B → y ∈ A.U i → y ∈ A.U j →
    ∃ h : E → UnitsA, DifferentiableAt ℂ (fun t => value (h t)) (p y) ∧
      ∀ᶠ z in 𝓝 y, A.weight i z - A.weight j z = h (p z)

/-- In the two horizontal frames a fiberwise multiplication must have
locally constant scalar in order to preserve the connections. -/
def parallel (A B : FrameCover Y) (m : Y → UnitsA) : Prop :=
  ∀ i j y, y ∈ A.U i → y ∈ B.U j →
    ∀ᶠ z in 𝓝 y, m z + A.weight i z - B.weight j z =
      m y + A.weight i y - B.weight j y

theorem pullAbsolute (A : FrameCover Y) (g : Z → Y) (hg : Continuous g) {W : Set Y}
    (h : A.absoluteOn W) : (A.comap g hg).absoluteOn (g ⁻¹' W) :=
  fun i j y hy hi hj => (hg.tendsto y).eventually (h (g i) (g j) (g y) hy hi hj)

theorem pullRelative (A : FrameCover Y) (g : Z → Y) (hg : Continuous g)
    {p : Y → E} {B : Set E} (h : A.relativeOn p B) : (A.comap g hg).relativeOn (p ∘ g) B := by
  intro i j y hy hi hj
  obtain ⟨u,du,eq⟩ := h (g i) (g j) (g y) hy hi hj
  exact ⟨u,du,(hg.tendsto y).eventually eq⟩

theorem pullParallel (A B : FrameCover Y) (g : Z → Y) (hg : Continuous g)
    {m : Y → UnitsA} (h : A.parallel B m) :
    (A.comap g hg).parallel (B.comap g hg) (m ∘ g) :=
  fun i j y hi hj => (hg.tendsto y).eventually (h (g i) (g j) (g y) hi hj)

theorem fiberAbsolute (A : FrameCover Y) (g : Z → Y) (hg : Continuous g)
    {p : Y → E} {B : Set E} (h : A.relativeOn p B) {t : E} (ht : t ∈ B)
    (e : ∀ z, p (g z) = t) : (A.comap g hg).absolute := by
  intro i j y hi hj
  obtain ⟨u,_,eq⟩ := h (g i) (g j) (g y) (by rw [e];exact ht) hi hj
  filter_upwards [(hg.tendsto y).eventually eq] with z hz
  exact hz.trans ((congrArg u ((e z).trans (e y).symm)).trans eq.self_of_nhds.symm)

end FrameCover

end ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
end

/-! Horizontal maps, transport and isomorphism classes. -/

noncomputable section
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open Filter Set Topology
open scoped Manifold ContDiff unitInterval
namespace ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

universe u v w
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- A flat line, specified in local horizontal frames. -/
abbrev AbsoluteLine (X : Type u) [TopologicalSpace X] :=
  {A : FrameCover X // A.absolute}

/-- The transport agrees with constant coordinates on every horizontal chart. -/
def FrameCover.carries (A : FrameCover X) (L : FramedLine X) : Prop :=
  ∀ i (p : C(I,X)), (∀ t, p t ∈ A.U i) →
    L (pathClass p) = A.weight i (p 1) - A.weight i (p 0)

theorem FrameCover.descend (A : FrameCover X) (h : A.absolute) :
    ∃ L : FramedLine X, A.carries L := by
  refine exists_descendPotentials A.U A.openU (fun x => ⟨x,A.mem x⟩) A.weight ?_
  intro i j x hi hj
  filter_upwards [h i j x hi hj] with y hy
  calc
    _ = (A.weight i y - A.weight j y) - (A.weight i x - A.weight j x) +
      (A.weight j y - A.weight j x) := by abel
    _ = _ := by rw [hy,sub_self,zero_add]

def transport (A : AbsoluteLine X) : FramedLine X :=
  Classical.choose (A.1.descend A.2)

theorem carries_transport (A : AbsoluteLine X) : A.1.carries (transport A) :=
  Classical.choose_spec (A.1.descend A.2)

theorem FrameCover.carries.unique {A : FrameCover X} {L M : FramedLine X}
    (h : A.carries L) (k : A.carries M) : L = M := by
  apply pathQuotient_ext
  intro p
  have e : (L-M) (pathClass p) = (0 : UnitsA) - 0 := by
    refine endpoint_formula_of_local (L-M) (fun _ => 0) ?_ p
    intro x
    refine ⟨A.U x,A.openU x,A.mem x,?_⟩
    intro q hq
    rw [AddMonoidHom.sub_apply,h x q hq,k x q hq,sub_self,sub_self]
  rwa [AddMonoidHom.sub_apply,sub_self,sub_eq_zero] at e

theorem FrameCover.carries.comap {A : FrameCover Y} {L : FramedLine Y}
    (h : A.carries L) (g : C(X,Y)) :
    (A.comap g g.continuous).carries (L.comp (chains g)) := by
  intro i p hp
  rw [AddMonoidHom.comp_apply,chains_apply]
  exact h (g i) (g.comp p) hp

/-- A change of bases is a parallel bundle isomorphism exactly if it
intertwines the path transports. -/
theorem parallel_iff (hl : HasLocalContractions X) (A B : AbsoluteLine X)
    (m : X → UnitsA) :
    A.1.parallel B.1 m ↔ ∀ p : C(I,X), transport A (pathClass p) =
      transport B (pathClass p) - m (p 1) + m (p 0) := by
  constructor
  · intro h p
    have eq : (transport B - transport A) (pathClass p) = m (p 1) - m (p 0) := by
      refine endpoint_formula_of_local _ m ?_ p
      intro x
      obtain ⟨W,hW,ho,hx⟩ := mem_nhds_iff.mp (h x x x (A.1.mem x) (B.1.mem x))
      refine ⟨W ∩ (A.1.U x ∩ B.1.U x),ho.inter ((A.1.openU x).inter (B.1.openU x)),
        ⟨hx,A.1.mem x,B.1.mem x⟩,?_⟩
      intro q hq
      rw [AddMonoidHom.sub_apply,carries_transport B x q (fun t => (hq t).2.2),
        carries_transport A x q (fun t => (hq t).2.1)]
      have a := (hW (hq 1).1).trans (hW (hq 0).1).symm
      change m (q 1) + A.1.weight x (q 1) - B.1.weight x (q 1) =
        m (q 0) + A.1.weight x (q 0) - B.1.weight x (q 0) at a
      calc
        _ = (m (q 0) + A.1.weight x (q 0) - B.1.weight x (q 0)) -
          (m (q 1) + A.1.weight x (q 1) - B.1.weight x (q 1)) + (m (q 1) - m (q 0)) := by abel
        _ = _ := by rw [a,sub_self,zero_add]
    rw [AddMonoidHom.sub_apply] at eq
    rw [← sub_sub_self (transport B (pathClass p)) (transport A (pathClass p)),eq]
    abel
  · intro e i j x hi hj
    obtain ⟨W,ho,hx,H,h0,h1,hH⟩ := hl x _ ((A.1.openU i).inter (B.1.openU j)) ⟨hi,hj⟩
    filter_upwards [ho.mem_nhds hx] with y hy
    let z : W := ⟨y,hy⟩
    let p : C(I,X) := ⟨fun t => H (t,z), by fun_prop⟩
    have e₀ : p 0 = x := h0 z
    have e₁ : p 1 = y := h1 z
    have t := e p
    rw [carries_transport A i p (fun r => (hH r z).1),
      carries_transport B j p (fun r => (hH r z).2),e₀,e₁] at t
    rw [← sub_add_cancel (A.1.weight i y) (A.1.weight i x),t]
    abel

def horizontalIso (A B : AbsoluteLine X) : Prop :=
  ∃ m : X → UnitsA, A.1.parallel B.1 m

theorem horizontalIso_equiv (X : Type*) [TopologicalSpace X] :
    Equivalence (horizontalIso (X := X)) := by
  refine ⟨?_,?_,?_⟩
  · intro A
    refine ⟨fun _ => 0,?_⟩
    intro i j y hi hj
    simp only [zero_add]
    exact A.2 i j y hi hj
  · rintro A B ⟨m,h⟩
    refine ⟨fun y => -m y,?_⟩
    intro i j y hi hj
    filter_upwards [h j i y hj hi] with z hz
    calc
      _ = -(m z + A.1.weight j z - B.1.weight i z) := by abel
      _ = _ := by rw [hz];abel
  · rintro A B C ⟨m,h⟩ ⟨n,k⟩
    refine ⟨fun y => n y + m y,?_⟩
    intro i j y hi hj
    filter_upwards [h i y y hi (B.1.mem y),k y j y (B.1.mem y) hj] with z hz kz
    calc
      _ = (m z + A.1.weight i z - B.1.weight y z) +
        (n z + B.1.weight y z - C.1.weight j z) := by abel
      _ = _ := by rw [hz,kz];abel

def horizontalSetoid (X : Type*) [TopologicalSpace X] : Setoid (AbsoluteLine X) :=
  ⟨horizontalIso,horizontalIso_equiv X⟩

/-- Isomorphism classes of flat holomorphic line atlases with connection d. -/
abbrev FlatModuli (X : Type*) [TopologicalSpace X] := Quotient (horizontalSetoid X)

def flatClass (A : AbsoluteLine X) : FlatModuli X := Quotient.mk _ A

theorem transport_iff (hl : HasLocalContractions X) (A B : AbsoluteLine X) :
    flatClass A = flatClass B ↔ line (transport A) = line (transport B) := by
  rw [flatClass,flatClass,line,line,Quotient.eq,Quotient.eq]
  change (∃ m, A.1.parallel B.1 m) ↔ gauge _ _
  exact exists_congr fun m => parallel_iff hl A B m

def toTransport (hl : HasLocalContractions X) : FlatModuli X → DeRham X :=
  Quotient.lift (fun A => line (transport A)) fun A B h =>
    (transport_iff hl A B).mp (Quotient.sound h)

theorem transport_surjective (hl : HasLocalContractions X) :
    Function.Surjective (toTransport hl) := by
  intro y
  induction y using Quotient.inductionOn with | h L =>
  obtain ⟨U,w,hw,hs⟩ := localFrames hl
  let A : FrameCover X := ⟨U,fun i x => L (w i x),fun i => (hw i).1,fun i => (hw i).2.1⟩
  have ha : A.absolute := by
    intro i j x hi hj
    filter_upwards [hs i j x hi hj] with y hy
    exact (map_sub L _ _).symm.trans ((congrArg L hy).trans (map_sub L _ _))
  have carries : A.carries L := fun i p hp => frame_formula (hw i).2.2 L p hp
  exact ⟨flatClass ⟨A,ha⟩,congrArg line ((carries_transport ⟨A,ha⟩).unique carries)⟩

/-- The horizontal atlas moduli and path-transport classes coincide. -/
def atlasEquiv (hl : HasLocalContractions X) : FlatModuli X ≃ DeRham X :=
  Equiv.ofBijective (toTransport hl)
    ⟨by
      intro a b
      induction a using Quotient.inductionOn with | h A =>
      induction b using Quotient.inductionOn with | h B =>
      exact (transport_iff hl A B).mpr,
    transport_surjective hl⟩

end ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
end
