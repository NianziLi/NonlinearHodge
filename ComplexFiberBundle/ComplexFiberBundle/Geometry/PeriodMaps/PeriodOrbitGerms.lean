import Mathlib.Order.Filter.Germ.Basic
import ComplexFiberBundle.Geometry.PeriodMaps.PeriodHolomorphicLifts

noncomputable section
open Filter
open scoped Topology

namespace NzLean.VariationNonabelianHodgeStructure.PeriodCharts.Variation

set_option maxHeartbeats 2400000

variable {S E I : Type*} {k : ℕ} [TopologicalSpace S] [TopologicalSpace (Point S k)]
  [NormedAddCommGroup E] [NormedSpace ℂ E] (V : Variation S E I k)
  {T : Type*} [NormedAddCommGroup T] [NormedSpace ℂ T] (g : T → S) (t : T)

/-- Germs over a prescribed map to the base, represented on a neighborhood
by holomorphic maps to the vector bundle. -/
abbrev LinearGerm :=
  {x : Germ (𝓝 t) (Point S k) // ∃ b : T → Point S k, x = Germ.ofFun b ∧
    ∀ᶠ u in 𝓝 t, V.PointHolAt b u ∧ (b u).base = g u}

/-- Germs over the same map to the base, now valued in the period quotient. -/
abbrev OrbitGerm :=
  {x : Germ (𝓝 t) (OrbitSpace V.fiber) // ∃ y : T → OrbitSpace V.fiber,
    x = Germ.ofFun y ∧ ∀ᶠ u in 𝓝 t, V.OrbitHolAt y u ∧ orbitBase V.fiber (y u) = g u}

def liftMap (a : V.LinearGerm g t) : V.OrbitGerm g t :=
  ⟨Germ.map (orbitMap V.fiber) a.val, by
    obtain ⟨b,he,hb⟩ := a.property
    refine ⟨orbitMap V.fiber ∘ b,?_,V.holomorphic_lift_iff.mpr ⟨b,?_⟩⟩
    · rw [he]
      rfl
    · exact hb.mono fun u hu => ⟨hu.1,rfl,hu.2⟩⟩

theorem liftMap_val (a : V.LinearGerm g t) :
    (V.liftMap g t a).val = Germ.map (orbitMap V.fiber) a.val := rfl

theorem liftMap_surjective : Function.Surjective (V.liftMap g t) := by
  intro y
  obtain ⟨f,he,hf⟩ := y.property
  obtain ⟨b,hb⟩ := V.holomorphic_lift_iff.mp hf
  let a : V.LinearGerm g t :=
    ⟨Germ.ofFun b,b,rfl,hb.mono fun _ hu => ⟨hu.1,hu.2.2⟩⟩
  refine ⟨a,Subtype.ext ?_⟩
  rw [he]
  change Germ.ofFun (l := 𝓝 t) (orbitMap V.fiber ∘ b) = Germ.ofFun f
  exact Germ.coe_eq.mpr (hb.mono fun _ hu => hu.2.1)

/-- In every local marking containing the initial value, the representatives
differ on a neighborhood by a single integral period in that marking. -/
def PeriodRelated (a b : V.LinearGerm g t) : Prop :=
  ∃ p q : T → Point S k, a.val = Germ.ofFun p ∧ b.val = Germ.ofFun q ∧
    (∀ᶠ u in 𝓝 t, V.PointHolAt p u ∧ (p u).base = g u) ∧
    (∀ᶠ u in 𝓝 t, V.PointHolAt q u ∧ (q u).base = g u) ∧
    V.LocalPeriodChange p q t

theorem liftMap_eq_iff (a b : V.LinearGerm g t) :
    V.liftMap g t a = V.liftMap g t b ↔ V.PeriodRelated g t a b := by
  have aux : ∀ p q : T → Point S k, a.val = Germ.ofFun p → b.val = Germ.ofFun q →
      V.PointHolAt p t → V.PointHolAt q t →
      (V.liftMap g t a = V.liftMap g t b ↔ V.LocalPeriodChange p q t) := by
    intro p q hp hq hp' hq'
    rw [Subtype.ext_iff,liftMap_val,liftMap_val,hp,hq]
    change Germ.ofFun (l := 𝓝 t) (orbitMap V.fiber ∘ p) =
      Germ.ofFun (orbitMap V.fiber ∘ q) ↔ _
    exact Germ.coe_eq.trans (V.holomorphic_lifts_agree_iff hp' hq')
  constructor
  · intro h
    obtain ⟨p,hp,hp'⟩ := a.property
    obtain ⟨q,hq,hq'⟩ := b.property
    exact ⟨p,q,hp,hq,hp',hq',(aux p q hp hq hp'.self_of_nhds.1 hq'.self_of_nhds.1).mp h⟩
  · rintro ⟨p,q,hp,hq,hp',hq',h⟩
    exact (aux p q hp hq hp'.self_of_nhds.1 hq'.self_of_nhds.1).mpr h

def periodSetoid : Setoid (V.LinearGerm g t) where
  r := V.PeriodRelated g t
  iseqv := by
    constructor
    · intro a
      exact (V.liftMap_eq_iff g t a a).mp rfl
    · intro a b h
      exact (V.liftMap_eq_iff g t b a).mp ((V.liftMap_eq_iff g t a b).mpr h).symm
    · intro a b c h k
      exact (V.liftMap_eq_iff g t a c).mp
        (((V.liftMap_eq_iff g t a b).mpr h).trans ((V.liftMap_eq_iff g t b c).mpr k))

/-- Quotienting the holomorphic lift germs by the local integral lattice
gives precisely the holomorphic orbit germs over the same base. -/
def orbitGermEquiv : Quotient (V.periodSetoid g t) ≃ V.OrbitGerm g t :=
  Equiv.ofBijective (Quotient.lift (V.liftMap g t) (fun a b => (V.liftMap_eq_iff g t a b).mpr))
    (by
      constructor
      · intro x y
        induction x using Quotient.inductionOn with
        | _ a =>
          induction y using Quotient.inductionOn with
          | _ b =>
            intro he
            exact Quotient.sound ((V.liftMap_eq_iff g t a b).mp he)
      · intro y
        obtain ⟨a,ha⟩ := V.liftMap_surjective g t y
        exact ⟨Quotient.mk _ a,ha⟩)

theorem orbitGermEquiv_mk (a : V.LinearGerm g t) :
    V.orbitGermEquiv g t (Quotient.mk _ a) = V.liftMap g t a := rfl

end NzLean.VariationNonabelianHodgeStructure.PeriodCharts.Variation
end
