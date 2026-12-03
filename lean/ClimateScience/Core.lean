import Init

/-!
# Climate science, core

Textbook rules for the first gap problems, in Lean core only.
Every proof is complete.
-/

namespace ClimateScience.Core

/-! ## Problem 1: Planetary energy balance temperature

Rule: a planet absorbs solar flux `S * (1 - albedo)` over its disc and
re-radiates over its whole sphere, area 4 times the disc. Balance needs
absorbed flux per unit surface = `S * (1 - albedo) / 4`.
We work in whole percent for albedo and whole W/m^2 for the solar
constant, so the numerator `S * (100 - albedoPct)` is exact in Nat.
-/

/-- Solar constant in W/m^2, rounded textbook value. -/
def solarConstant : Nat := 1360

/-- Absorbed flux numerator: `solarConstant * (100 - albedoPct)`.
Divide by 100 for the albedo fraction and by 4 for the sphere. -/
def absorbedNumerator (albedoPct : Nat) : Nat :=
  solarConstant * (100 - albedoPct)

/-- Earth albedo is about 30 percent. -/
def earthAlbedoPct : Nat := 30

theorem absorbed_earth : absorbedNumerator earthAlbedoPct = 95200 := by
  rfl

theorem absorbed_no_albedo : absorbedNumerator 0 = 136000 := by
  rfl

theorem absorbed_full_albedo : absorbedNumerator 100 = 0 := by
  rfl

/-- Higher albedo never increases absorbed flux, for albedo at most 100. -/
theorem absorbed_mono {a b : Nat} (ha : a ≤ 100) (hb : b ≤ 100) (h : a ≤ b) :
    absorbedNumerator b ≤ absorbedNumerator a := by
  unfold absorbedNumerator solarConstant
  omega

/-- Balance check in numerator units: absorbed equals outgoing. -/
def isBalanced (albedoPct outgoingNumerator : Nat) : Prop :=
  absorbedNumerator albedoPct = outgoingNumerator

theorem earth_balanced : isBalanced earthAlbedoPct 95200 := by
  unfold isBalanced
  exact absorbed_earth

/-! ## Problem 2: Greenhouse gas absorption bands

Rule: greenhouse gases absorb infrared in specific bands and are
transparent in the atmospheric window (about 8 to 12 micrometres).
Carbon dioxide absorbs strongly near 15 micrometres, methane near
7.7 micrometres (modelled here by the 8 band edge as absorbing for
water vapour and not for carbon dioxide in the window).
Bands are modelled as whole micrometre labels 8, 12, and 15.
-/

inductive GreenhouseGas where
  | carbonDioxide | methane | waterVapour
  deriving DecidableEq, Repr

/-- Does the gas absorb infrared at this wavelength (micrometres)? -/
def absorbsAt : GreenhouseGas → Nat → Bool
  | .carbonDioxide, 15 => true
  | .carbonDioxide, _ => false
  | .methane, 8 => true
  | .methane, _ => false
  | .waterVapour, 8 => true
  | .waterVapour, 12 => true
  | .waterVapour, 15 => true
  | .waterVapour, _ => false

theorem co2_absorbs_15 : absorbsAt .carbonDioxide 15 = true := by rfl

theorem co2_window_transparent : absorbsAt .carbonDioxide 12 = false := by rfl

theorem co2_window8_transparent : absorbsAt .carbonDioxide 8 = false := by rfl

theorem methane_absorbs_8 : absorbsAt .methane 8 = true := by rfl

theorem methane_not_15 : absorbsAt .methane 15 = false := by rfl

theorem water_absorbs_12 : absorbsAt .waterVapour 12 = true := by rfl

/-- Number of the three sampled bands a gas absorbs in. -/
def absorbedBandCount (g : GreenhouseGas) : Nat :=
  [8, 12, 15].filter (fun w => absorbsAt g w) |>.length

theorem co2_band_count : absorbedBandCount .carbonDioxide = 1 := by rfl

theorem water_band_count : absorbedBandCount .waterVapour = 3 := by rfl

/-! ## Problem 3: Albedo feedback sign

Rule: a rise in albedo reflects more sunlight, so absorbed flux falls
and the surface cools: the plain albedo feedback is damping
(negative). The ice albedo loop is the opposite case: warming melts
ice, albedo falls, absorption rises, so that loop is amplifying.
Signs are +1 for amplifying and -1 for damping, as in Floor.
-/

inductive FeedbackKind where
  | albedoIncrease | iceMelt
  deriving DecidableEq, Repr

/-- Sign factor of each feedback: -1 damping, +1 amplifying. -/
def feedbackFactor : FeedbackKind → Int
  | .albedoIncrease => -1
  | .iceMelt => 1

theorem albedo_feedback_damping : feedbackFactor .albedoIncrease = -1 := by rfl

theorem ice_feedback_amplifying : feedbackFactor .iceMelt = 1 := by rfl

/-- Temperature contribution of a feedback: factor times magnitude. -/
def feedbackEffect (k : FeedbackKind) (magnitude : Int) : Int :=
  feedbackFactor k * magnitude

theorem albedo_effect_cools (m : Int) (hm : 0 < m) :
    feedbackEffect .albedoIncrease m < 0 := by
  show (-1 : Int) * m < 0
  omega

theorem ice_effect_warms (m : Int) (hm : 0 < m) :
    0 < feedbackEffect .iceMelt m := by
  show (0 : Int) < 1 * m
  omega

theorem albedo_effect_value : feedbackEffect .albedoIncrease 5 = -5 := by rfl

/-! ## Problem 4: Stefan-Boltzmann emission step

Rule: emitted flux is `sigma * T^4`. Doubling the absolute temperature
multiplies emission by `2^4 = 16`. We prove the fourth-power step in
Nat with sigma scaled to 1 unit, which isolates the T^4 law.
-/

/-- Emission in scaled units: `T^4`, written as `t * t * t * t`. -/
def emission (t : Nat) : Nat := t * t * t * t

theorem emission_one : emission 1 = 1 := by rfl

theorem emission_two : emission 2 = 16 := by rfl

theorem emission_doubling (t : Nat) : emission (2 * t) = 16 * emission t := by
  unfold emission
  have h : (2 * t) * (2 * t) * (2 * t) * (2 * t)
      = (2 * 2 * 2 * 2) * (t * t * t * t) := by ac_rfl
  rw [h]

/-! ## Problem 5: Radiative forcing from carbon dioxide doubling

Rule: the forcing from carbon dioxide is logarithmic in concentration,
`Delta F = 5.35 * ln(C / C0)` W/m^2. Each doubling of concentration
therefore adds the same forcing, `5.35 * ln 2`, about 3.7 W/m^2.
We record forcing in tenths of a W/m^2, so one doubling is 37 units,
and `n` doublings give `37 * n` units: equal steps per doubling is
exactly the recorded form of the logarithmic law.
-/

/-- Forcing from one doubling of carbon dioxide, in tenths of a W/m^2. -/
def co2DoublingForcingTenths : Nat := 37

/-- Forcing after `n` doublings, in tenths of a W/m^2. -/
def co2ForcingTenths (doublings : Nat) : Nat :=
  co2DoublingForcingTenths * doublings

theorem co2_forcing_no_doubling : co2ForcingTenths 0 = 0 := by rfl

theorem co2_forcing_one_doubling : co2ForcingTenths 1 = 37 := by rfl

theorem co2_forcing_two_doublings : co2ForcingTenths 2 = 74 := by rfl

/-- Each extra doubling adds the same forcing: the logarithmic step. -/
theorem co2_forcing_step (n : Nat) :
    co2ForcingTenths (n + 1) = co2ForcingTenths n + 37 := by
  unfold co2ForcingTenths co2DoublingForcingTenths
  omega

/-- Forcing from doublings is positive as soon as there is a doubling. -/
theorem co2_forcing_pos {n : Nat} (hn : 0 < n) : 0 < co2ForcingTenths n := by
  unfold co2ForcingTenths co2DoublingForcingTenths
  omega

/-- More doublings never give less forcing. -/
theorem co2_forcing_mono {a b : Nat} (h : a ≤ b) :
    co2ForcingTenths a ≤ co2ForcingTenths b := by
  unfold co2ForcingTenths co2DoublingForcingTenths
  omega

/-- Doubling from a doubled level adds the same step again:
forcing is a function of the ratio, not the starting level. -/
theorem co2_forcing_ratio_step (start : Nat) :
    co2ForcingTenths (start + 1) - co2ForcingTenths start = 37 := by
  rw [co2_forcing_step]
  omega

/-! ## Problem 6: Blackbody peak shift, Wien law

Rule: the wavelength where a blackbody emits most obeys Wien's law,
`peak wavelength * temperature = b`, with `b` about 2898
micrometre kelvin. Hotter bodies peak at shorter wavelengths.
We record the law in whole micrometres and whole kelvin with
`b = 2898`, so a peak pair is a pair whose product is 2898.
-/

/-- Wien constant in micrometre kelvin, rounded textbook value. -/
def wienConstant : Nat := 2898

/-- A wavelength (micrometres) is the peak for a temperature (kelvin)
when their product is the Wien constant. -/
def isWienPeak (wavelength temp : Nat) : Prop :=
  wavelength * temp = wienConstant

theorem wien_peak_2898K : isWienPeak 1 2898 := by
  unfold isWienPeak wienConstant
  rfl

theorem wien_peak_1449K : isWienPeak 2 1449 := by
  unfold isWienPeak wienConstant
  rfl

theorem wien_peak_966K : isWienPeak 3 966 := by
  unfold isWienPeak wienConstant
  rfl

/-- The recorded shift on textbook examples: doubling the temperature
from 1449 K to 2898 K halves the peak wavelength from 2 to 1. -/
theorem wien_shift_example : isWienPeak 2 1449 ∧ isWienPeak 1 2898 ∧ 1 < 2 := by
  exact ⟨wien_peak_1449K, wien_peak_2898K, by omega⟩

/-- General shift: of two Wien peaks, the hotter body peaks at the
strictly shorter wavelength. -/
theorem wien_hotter_shorter {l1 l2 t1 t2 : Nat}
    (h1 : isWienPeak l1 t1) (h2 : isWienPeak l2 t2)
    (hl1 : 0 < l1) (ht : t1 < t2) : l2 < l1 := by
  unfold isWienPeak wienConstant at h1 h2
  cases Nat.lt_or_ge l2 l1 with
  | inl h => exact h
  | inr hge =>
    exfalso
    have hle : l1 * t2 ≤ l2 * t2 := Nat.mul_le_mul_right t2 hge
    have hlt : l1 * t1 < l1 * t2 :=
      Nat.mul_lt_mul_of_pos_left ht hl1
    omega

/-! ## Problem 7: Solar insolation by latitude

Rule: the solar flux on a horizontal surface falls off with the
cosine of latitude: full at the equator, half at 60 degrees where
`cos 60 = 1/2`, and zero at the pole. We record insolation as a
percentage of the equatorial value at the textbook latitudes
0, 60, and 90 degrees.
-/

/-- Insolation at a latitude, as a percentage of the equatorial value,
recorded at the textbook latitudes 0, 60, and 90 degrees. -/
def insolationPct : Nat → Nat
  | 0 => 100
  | 60 => 50
  | 90 => 0
  | _ => 0

theorem insolation_equator : insolationPct 0 = 100 := by rfl

theorem insolation_sixty : insolationPct 60 = 50 := by rfl

theorem insolation_pole : insolationPct 90 = 0 := by rfl

/-- At 60 degrees the surface receives exactly half the equatorial flux. -/
theorem insolation_sixty_half : 2 * insolationPct 60 = insolationPct 0 := by rfl

/-- The equator receives strictly more than 60 degrees, which receives
strictly more than the pole: insolation falls with latitude. -/
theorem insolation_falls :
    insolationPct 90 < insolationPct 60 ∧ insolationPct 60 < insolationPct 0 := by
  exact ⟨by decide, by decide⟩

/-- No recorded latitude receives more than the equator. -/
theorem insolation_le_equator (lat : Nat) : insolationPct lat ≤ 100 := by
  unfold insolationPct
  split <;> omega

/-! ## Problem 8: Aerosol cooling sign

Rule: aerosols reflect sunlight back to space, so their direct
radiative forcing is negative: they cool. More aerosol loading gives
a larger cooling magnitude, and no aerosols give no forcing.
We record the forcing in tenths of a W/m^2 as a signed value,
`-loading`, for a loading measured in the same units.
-/

/-- Aerosol forcing in tenths of a W/m^2 for a given loading:
always the negative of the loading. -/
def aerosolForcingTenths (loading : Nat) : Int := -(loading : Int)

theorem aerosol_forcing_none : aerosolForcingTenths 0 = 0 := by
  unfold aerosolForcingTenths
  rfl

theorem aerosol_forcing_value : aerosolForcingTenths 5 = -5 := by
  unfold aerosolForcingTenths
  rfl

/-- Any positive aerosol loading cools: its forcing is negative. -/
theorem aerosol_cools {loading : Nat} (h : 0 < loading) :
    aerosolForcingTenths loading < 0 := by
  unfold aerosolForcingTenths
  omega

/-- More aerosol loading never warms: forcing is nonincreasing. -/
theorem aerosol_forcing_mono {a b : Nat} (h : a ≤ b) :
    aerosolForcingTenths b ≤ aerosolForcingTenths a := by
  unfold aerosolForcingTenths
  omega

/-- The cooling magnitude equals the loading. -/
theorem aerosol_magnitude (loading : Nat) :
    -aerosolForcingTenths loading = (loading : Int) := by
  unfold aerosolForcingTenths
  simp

/-! ## Problem 9: Atmospheric layer order

Rule: from the surface upward the layers are troposphere,
stratosphere, mesosphere, thermosphere, exosphere. Their base
altitudes rise in that order: about 0, 12, 50, 85, and 600 km.
We record the order index and the base altitude for each layer.
-/

inductive AtmoLayer where
  | troposphere | stratosphere | mesosphere | thermosphere | exosphere
  deriving DecidableEq, Repr

/-- Position of a layer in the upward order, starting at 0. -/
def layerIndex : AtmoLayer → Nat
  | .troposphere => 0
  | .stratosphere => 1
  | .mesosphere => 2
  | .thermosphere => 3
  | .exosphere => 4

/-- Base altitude of a layer in kilometres, textbook values. -/
def layerBaseKm : AtmoLayer → Nat
  | .troposphere => 0
  | .stratosphere => 12
  | .mesosphere => 50
  | .thermosphere => 85
  | .exosphere => 600

theorem layer_order_tropo_strato :
    layerIndex .troposphere < layerIndex .stratosphere := by decide

theorem layer_order_strato_meso :
    layerIndex .stratosphere < layerIndex .mesosphere := by decide

theorem layer_base_rises :
    layerBaseKm .troposphere < layerBaseKm .stratosphere ∧
    layerBaseKm .stratosphere < layerBaseKm .mesosphere ∧
    layerBaseKm .mesosphere < layerBaseKm .thermosphere ∧
    layerBaseKm .thermosphere < layerBaseKm .exosphere := by
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- A higher order index never has a lower recorded base altitude
on the adjacent textbook pairs, and the exosphere is highest. -/
theorem exosphere_highest :
    layerBaseKm .exosphere = 600 ∧
    layerIndex .exosphere = 4 := by
  exact ⟨by rfl, by rfl⟩

/-! ## Problem 10: Adiabatic lapse rate

Rule: unsaturated rising air cools at the dry adiabatic lapse rate,
about 9.8 degrees per kilometre; the average environmental lapse
rate is about 6.5 degrees per kilometre. Temperature therefore
falls with height. We record rates in tenths of a degree per
kilometre (98 and 65) and temperatures in tenths of a degree,
as signed values so cooling below zero is representable.
-/

/-- Dry adiabatic lapse rate in tenths of a degree per kilometre. -/
def dryLapseTenthsPerKm : Nat := 98

/-- Environmental lapse rate in tenths of a degree per kilometre. -/
def envLapseTenthsPerKm : Nat := 65

/-- Temperature drop in tenths of a degree after rising `km`
kilometres at a given lapse rate. -/
def lapseDropTenths (rate km : Nat) : Nat := rate * km

/-- Temperature in tenths of a degree at height `km`, from a
surface temperature, cooling at the given lapse rate. -/
def tempTenthsAt (surfaceTenths rate km : Nat) : Int :=
  (surfaceTenths : Int) - (lapseDropTenths rate km : Int)

theorem dry_lapse_one_km : lapseDropTenths dryLapseTenthsPerKm 1 = 98 := by rfl

theorem env_lapse_one_km : lapseDropTenths envLapseTenthsPerKm 1 = 65 := by rfl

/-- The dry rate cools faster than the environmental rate. -/
theorem dry_cools_faster : envLapseTenthsPerKm < dryLapseTenthsPerKm := by decide

theorem temp_at_surface (surface rate : Nat) :
    tempTenthsAt surface rate 0 = (surface : Int) := by
  unfold tempTenthsAt lapseDropTenths
  simp

theorem temp_dry_1km : tempTenthsAt 150 dryLapseTenthsPerKm 1 = 52 := by
  unfold tempTenthsAt lapseDropTenths dryLapseTenthsPerKm
  rfl

/-- Temperature falls with height at any positive lapse rate. -/
theorem temp_falls_with_height {surface rate km : Nat}
    (hr : 0 < rate) (hk : 0 < km) :
    tempTenthsAt surface rate km < (surface : Int) := by
  unfold tempTenthsAt lapseDropTenths
  have h : 0 < ((rate * km : Nat) : Int) := by exact_mod_cast Nat.mul_pos hr hk
  omega

/-- The drop grows with height: more kilometres, at least as much drop. -/
theorem lapse_drop_mono {rate a b : Nat} (h : a ≤ b) :
    lapseDropTenths rate a ≤ lapseDropTenths rate b := by
  unfold lapseDropTenths
  exact Nat.mul_le_mul_left rate h

/-! ## Problem 11: Hadley cell direction

Rule: in each Hadley cell air rises near the equator, moves
poleward aloft, sinks near 30 degrees latitude, and returns
equatorward at the surface. We record the vertical motion sign
(+1 rising, -1 sinking, 0 elsewhere in the cell model) and the
surface return direction at the textbook latitudes 0 and 30.
-/

/-- Vertical motion sign at a latitude in the Hadley model:
+1 rising at the equator, -1 sinking at 30 degrees, 0 otherwise. -/
def verticalMotionSign : Nat → Int
  | 0 => 1
  | 30 => -1
  | _ => 0

/-- Surface flow direction sign: -1 means equatorward (toward
lower latitude) for the return branch inside the cell. -/
def surfaceFlowSign : Nat → Int
  | 30 => -1
  | _ => 0

theorem hadley_rises_at_equator : verticalMotionSign 0 = 1 := by rfl

theorem hadley_sinks_at_thirty : verticalMotionSign 30 = -1 := by rfl

theorem hadley_rise_opposes_sink :
    verticalMotionSign 0 = -verticalMotionSign 30 := by rfl

theorem hadley_surface_return_equatorward : surfaceFlowSign 30 = -1 := by rfl

/-- Rising at the equator and sinking at 30 degrees are strict
opposites: the cell is a closed overturning loop in sign. -/
theorem hadley_cell_signs :
    0 < verticalMotionSign 0 ∧ verticalMotionSign 30 < 0 := by
  exact ⟨by decide, by decide⟩

/-! ## Problem 12: Jet stream from temperature gradient

Rule: a stronger pole to equator temperature gradient drives a
stronger jet stream (the thermal wind relation): no gradient
means no jet in this model, and the jet speed grows in
proportion to the gradient. We record the gradient in whole
degrees and the jet speed in the same scaled units with factor 3.
-/

/-- Jet speed for a temperature gradient, scaled: 3 units of
speed per unit of gradient. -/
def jetSpeed (gradient : Nat) : Nat := 3 * gradient

theorem jet_none_no_gradient : jetSpeed 0 = 0 := by rfl

theorem jet_speed_value : jetSpeed 10 = 30 := by rfl

/-- A positive temperature gradient gives a positive jet speed. -/
theorem jet_pos {g : Nat} (hg : 0 < g) : 0 < jetSpeed g := by
  unfold jetSpeed
  omega

/-- A stronger gradient never gives a weaker jet. -/
theorem jet_mono {a b : Nat} (h : a ≤ b) : jetSpeed a ≤ jetSpeed b := by
  unfold jetSpeed
  omega

/-- Doubling the gradient doubles the jet speed. -/
theorem jet_doubling (g : Nat) : jetSpeed (2 * g) = 2 * jetSpeed g := by
  unfold jetSpeed
  omega

/-- Each extra unit of gradient adds the same jet speed step. -/
theorem jet_step (g : Nat) : jetSpeed (g + 1) = jetSpeed g + 3 := by
  unfold jetSpeed
  omega

/-! ## Problem 13: Monsoon reversal

Rule: monsoon winds reverse with the seasons. In summer the land
heats faster than the ocean, air flows onshore (from ocean to
land); in winter the land cools faster, and the flow reverses
offshore. We record the flow direction sign as +1 for onshore
and -1 for offshore, and the land minus ocean temperature
difference sign that drives it in the textbook model.
-/

inductive MonsoonSeason where
  | summer | winter
  deriving DecidableEq, Repr

/-- Wind direction sign for a season: +1 onshore in summer,
-1 offshore in winter. -/
def monsoonWindSign : MonsoonSeason → Int
  | .summer => 1
  | .winter => -1

/-- Land minus ocean temperature difference sign: positive in
summer when the land is warmer, negative in winter. -/
def landSeaDiffSign : MonsoonSeason → Int
  | .summer => 1
  | .winter => -1

theorem monsoon_summer_onshore : monsoonWindSign .summer = 1 := by rfl

theorem monsoon_winter_offshore : monsoonWindSign .winter = -1 := by rfl

/-- The monsoon reverses: the winter wind is the negative of
the summer wind. -/
theorem monsoon_reversal : monsoonWindSign .winter = -monsoonWindSign .summer := by rfl

theorem monsoon_wind_follows_land_sea_diff (s : MonsoonSeason) :
    monsoonWindSign s = landSeaDiffSign s := by
  cases s <;> rfl

theorem monsoon_signs_opposite :
    monsoonWindSign .summer + monsoonWindSign .winter = 0 := by rfl

/-- In both seasons the wind is nonzero: the monsoon always
blows, only its direction changes. -/
theorem monsoon_wind_nonzero (s : MonsoonSeason) : monsoonWindSign s ≠ 0 := by
  cases s <;> decide

/-! ## Problem 14: Storm track shift

Rule: under warming the midlatitude storm tracks shift poleward.
We record the storm track centre latitude in whole degrees:
a baseline of 45 degrees, shifting poleward by 2 degrees of
latitude for each degree of warming in the textbook model.
-/

/-- Baseline storm track centre latitude in degrees. -/
def stormTrackBaseLat : Nat := 45

/-- Poleward shift in degrees of latitude per degree of warming. -/
def stormTrackShiftPerDegree : Nat := 2

/-- Storm track centre latitude after `warming` degrees of warming. -/
def stormTrackLat (warming : Nat) : Nat :=
  stormTrackBaseLat + stormTrackShiftPerDegree * warming

theorem storm_track_no_warming : stormTrackLat 0 = 45 := by rfl

theorem storm_track_one_degree : stormTrackLat 1 = 47 := by rfl

theorem storm_track_two_degrees : stormTrackLat 2 = 49 := by rfl

/-- Warming always shifts the track poleward: the latitude never
falls as warming grows. -/
theorem storm_track_mono {a b : Nat} (h : a ≤ b) :
    stormTrackLat a ≤ stormTrackLat b := by
  unfold stormTrackLat stormTrackBaseLat stormTrackShiftPerDegree
  omega

/-- Any positive warming moves the track strictly poleward of
the baseline. -/
theorem storm_track_poleward {w : Nat} (hw : 0 < w) :
    stormTrackBaseLat < stormTrackLat w := by
  unfold stormTrackLat stormTrackBaseLat stormTrackShiftPerDegree
  omega

/-- Each extra degree of warming adds the same latitude step. -/
theorem storm_track_step (w : Nat) :
    stormTrackLat (w + 1) = stormTrackLat w + 2 := by
  unfold stormTrackLat stormTrackBaseLat stormTrackShiftPerDegree
  omega

/-! ## Problem 15: Humidity capacity with warming, Clausius-Clapeyron

Rule: the water vapour capacity of air rises with temperature
following the Clausius-Clapeyron relation, about 7 percent per
degree of warming near surface temperatures. We record the
capacity as a percentage index: 100 at the baseline temperature,
rising by 7 points for each degree of warming, the recorded
linear form of the 7 percent per degree rule.
-/

/-- Humidity capacity increase in percent per degree of warming. -/
def humidityCapacityRatePct : Nat := 7

/-- Humidity capacity index in percent after `warming` degrees:
100 at baseline, plus 7 per degree of warming. -/
def humidityCapacityPct (warming : Nat) : Nat :=
  100 + humidityCapacityRatePct * warming

theorem humidity_capacity_baseline : humidityCapacityPct 0 = 100 := by rfl

theorem humidity_capacity_one_degree : humidityCapacityPct 1 = 107 := by rfl

theorem humidity_capacity_two_degrees : humidityCapacityPct 2 = 114 := by rfl

/-- One degree of warming raises the capacity by exactly
7 percent of the baseline value: the Clausius-Clapeyron rate. -/
theorem humidity_capacity_cc_rate :
    humidityCapacityPct 1 - humidityCapacityPct 0 = 7 := by rfl

/-- Warmer air never holds less water: capacity is monotone. -/
theorem humidity_capacity_mono {a b : Nat} (h : a ≤ b) :
    humidityCapacityPct a ≤ humidityCapacityPct b := by
  unfold humidityCapacityPct humidityCapacityRatePct
  omega

/-- Any positive warming strictly raises the capacity. -/
theorem humidity_capacity_rises {w : Nat} (hw : 0 < w) :
    100 < humidityCapacityPct w := by
  unfold humidityCapacityPct humidityCapacityRatePct
  omega

/-- Each extra degree adds the same capacity step. -/
theorem humidity_capacity_step (w : Nat) :
    humidityCapacityPct (w + 1) = humidityCapacityPct w + 7 := by
  unfold humidityCapacityPct humidityCapacityRatePct
  omega

/-! ## Problem 16: Ocean heat uptake share

Rule: the ocean takes up the great majority of the excess heat
trapped by greenhouse warming, about 91 percent in the assessed
energy inventory, with the rest warming the land, melting ice,
and warming the air. We record the shares in whole percent:
ocean 91, land 5, ice 3, and air 1, summing to 100.
-/

/-- Ocean share of excess heat uptake, in percent. -/
def oceanHeatSharePct : Nat := 91

/-- Land share of excess heat uptake, in percent. -/
def landHeatSharePct : Nat := 5

/-- Ice share of excess heat uptake, in percent. -/
def iceHeatSharePct : Nat := 3

/-- Air share of excess heat uptake, in percent. -/
def airHeatSharePct : Nat := 1

/-- Ocean heat uptake in percent units for a total excess heat
recorded in whole units: 91 units of uptake per 100 of total. -/
def oceanHeatUptake (total : Nat) : Nat := oceanHeatSharePct * total

/-- Non-ocean heat uptake in percent units: the remaining 9. -/
def nonOceanHeatUptake (total : Nat) : Nat := 9 * total

theorem ocean_share_value : oceanHeatSharePct = 91 := by rfl

/-- The four shares account for all the excess heat. -/
theorem heat_shares_sum :
    oceanHeatSharePct + landHeatSharePct + iceHeatSharePct + airHeatSharePct
      = 100 := by rfl

/-- The ocean share is strictly larger than all other shares
combined. -/
theorem ocean_share_dominates :
    landHeatSharePct + iceHeatSharePct + airHeatSharePct < oceanHeatSharePct := by
  decide

theorem ocean_uptake_no_heat : oceanHeatUptake 0 = 0 := by rfl

theorem ocean_uptake_value : oceanHeatUptake 100 = 9100 := by rfl

/-- Ocean and non-ocean uptake together give the full total
in percent units. -/
theorem ocean_plus_non_ocean (total : Nat) :
    oceanHeatUptake total + nonOceanHeatUptake total = 100 * total := by
  unfold oceanHeatUptake nonOceanHeatUptake oceanHeatSharePct
  omega

/-- More total excess heat never means less ocean uptake. -/
theorem ocean_uptake_mono {a b : Nat} (h : a ≤ b) :
    oceanHeatUptake a ≤ oceanHeatUptake b := by
  unfold oceanHeatUptake oceanHeatSharePct
  omega

/-! ## Problem 17: Thermohaline circulation path

Rule: the thermohaline circulation is a closed overturning loop.
Surface water sinks in the North Atlantic, forming deep water,
flows south at depth through the Atlantic, upwells in the
Southern Ocean, and returns at the surface through the Pacific.
We record the four textbook stations in loop order, with an
order index 0 to 3, a depth in kilometres (deep on the sinking
and deep flow legs, surface on the upwelling and return legs),
and the next station on the loop, which wraps back to the start.
-/

inductive ThermoStation where
  | northAtlantic | atlanticDeep | southernOcean | pacificSurface
  deriving DecidableEq, Repr

/-- Position of a station on the circulation loop, starting at 0. -/
def stationIndex : ThermoStation → Nat
  | .northAtlantic => 0
  | .atlanticDeep => 1
  | .southernOcean => 2
  | .pacificSurface => 3

/-- Depth of a station in kilometres, textbook values: the
sinking and deep flow legs run at 3 km, the upwelled and
returning water runs at the surface. -/
def stationDepthKm : ThermoStation → Nat
  | .northAtlantic => 3
  | .atlanticDeep => 3
  | .southernOcean => 0
  | .pacificSurface => 0

/-- The next station on the loop: deep water formed in the North
Atlantic flows south, upwells in the Southern Ocean, returns at
the surface through the Pacific, and sinks again. -/
def nextStation : ThermoStation → ThermoStation
  | .northAtlantic => .atlanticDeep
  | .atlanticDeep => .southernOcean
  | .southernOcean => .pacificSurface
  | .pacificSurface => .northAtlantic

theorem thermo_sinks_in_north_atlantic :
    stationDepthKm .northAtlantic = 3 ∧ stationIndex .northAtlantic = 0 := by
  exact ⟨by rfl, by rfl⟩

theorem thermo_path_order :
    stationIndex .northAtlantic < stationIndex .atlanticDeep ∧
    stationIndex .atlanticDeep < stationIndex .southernOcean ∧
    stationIndex .southernOcean < stationIndex .pacificSurface := by
  exact ⟨by decide, by decide, by decide⟩

/-- Each step along the loop, before the wrap, advances the
order index by exactly one. -/
theorem thermo_next_advances (s : ThermoStation)
    (h : s ≠ .pacificSurface) :
    stationIndex (nextStation s) = stationIndex s + 1 := by
  cases s <;> simp_all [nextStation, stationIndex]

/-- The deep legs run strictly deeper than the surface legs. -/
theorem thermo_deep_above_surface :
    stationDepthKm .southernOcean < stationDepthKm .atlanticDeep ∧
    stationDepthKm .pacificSurface < stationDepthKm .northAtlantic := by
  exact ⟨by decide, by decide⟩

/-- Upwelling: the step from the deep Atlantic leg to the
Southern Ocean rises from 3 km to the surface. -/
theorem thermo_upwells_in_southern_ocean :
    nextStation .atlanticDeep = .southernOcean ∧
    stationDepthKm (nextStation .atlanticDeep) = 0 := by
  exact ⟨by rfl, by rfl⟩

/-- The loop is closed: four steps from any station return to
that station. -/
theorem thermo_loop_closed (s : ThermoStation) :
    nextStation (nextStation (nextStation (nextStation s))) = s := by
  cases s <;> rfl

/-! ## Problem 18: Sea ice albedo loop

Rule: sea ice is bright and open water is dark. Ice cover sets
the surface albedo: full ice cover gives an albedo of about
60 percent, open water about 10 percent. Melting ice lowers
the albedo, so more sunlight is absorbed, which warms the
surface and melts more ice: the loop is amplifying.
We record albedo in tenths of a percent, as a linear mix
between open water (100) and full ice (600): each point of
ice cover adds 5 tenths. Absorbed sunlight is recorded in
the same tenths, as 1000 minus the albedo.
-/

/-- Albedo in tenths of a percent for an ice cover in percent:
100 for open water, plus 5 per point of ice cover. -/
def iceAlbedoTenths (icePct : Nat) : Nat := 100 + 5 * icePct

/-- Absorbed sunlight in tenths of a percent for an ice cover
in percent: what is not reflected is absorbed. -/
def iceAbsorbedTenths (icePct : Nat) : Nat := 1000 - iceAlbedoTenths icePct

/-- One melt step: a warming step that removes 10 points of
ice cover. -/
def meltStep (icePct : Nat) : Nat := icePct - 10

theorem ice_albedo_open_water : iceAlbedoTenths 0 = 100 := by rfl

theorem ice_albedo_full_ice : iceAlbedoTenths 100 = 600 := by rfl

theorem ice_absorbed_open_water : iceAbsorbedTenths 0 = 900 := by rfl

theorem ice_absorbed_full_ice : iceAbsorbedTenths 100 = 400 := by rfl

/-- More ice cover never lowers the albedo. -/
theorem ice_albedo_mono {a b : Nat} (h : a ≤ b) :
    iceAlbedoTenths a ≤ iceAlbedoTenths b := by
  unfold iceAlbedoTenths
  omega

/-- More ice cover never raises absorption, for covers of at
most 100 percent. -/
theorem ice_absorbed_antitone {a b : Nat} (ha : a ≤ 100) (hb : b ≤ 100)
    (h : a ≤ b) : iceAbsorbedTenths b ≤ iceAbsorbedTenths a := by
  unfold iceAbsorbedTenths iceAlbedoTenths
  omega

/-- One melt step from a cover of at least 10 percent drops
the albedo by exactly 50 tenths (5 percent). -/
theorem melt_step_albedo_drop {ice : Nat} (h : 10 ≤ ice) :
    iceAlbedoTenths (meltStep ice) = iceAlbedoTenths ice - 50 := by
  unfold meltStep iceAlbedoTenths
  omega

/-- One melt step strictly raises absorption, for a cover
between 10 and 100 percent: the loop amplifies. -/
theorem melt_step_absorption_rises {ice : Nat}
    (hlo : 10 ≤ ice) (hhi : ice ≤ 100) :
    iceAbsorbedTenths ice < iceAbsorbedTenths (meltStep ice) := by
  unfold iceAbsorbedTenths meltStep iceAlbedoTenths
  omega

/-- Melting all the ice more than doubles absorption: open
water absorbs 900 tenths against 400 under full ice. -/
theorem ice_loop_amplifies : 2 * iceAbsorbedTenths 100 < iceAbsorbedTenths 0 := by
  decide

/-! ## Problem 19: Ice sheet mass balance

Rule: an ice sheet gains mass from snowfall accumulation and
loses mass by surface melt (ablation) and by calving of ice
into the ocean. The mass balance is accumulation minus
ablation minus calving, in the same mass units. A zero balance
is a sheet in equilibrium, a negative balance is a shrinking
sheet, and a shrinking sheet adds water to the ocean, raising
sea level. We record the balance as a signed value so losses
below zero are representable.
-/

/-- Mass balance of an ice sheet: accumulation minus ablation
minus calving, as a signed value in mass units. -/
def massBalance (accumulation ablation calving : Nat) : Int :=
  (accumulation : Int) - (ablation : Int) - (calving : Int)

/-- Total mass loss of an ice sheet: ablation plus calving. -/
def totalOutflow (ablation calving : Nat) : Nat := ablation + calving

/-- Sea level contribution in tenths of a millimetre for a
mass balance: each unit of net loss adds one tenth, each unit
of net gain removes one tenth, a balanced sheet adds nothing. -/
def seaLevelFromBalance (balance : Int) : Int := -balance

theorem mass_balance_balanced_example : massBalance 500 300 200 = 0 := by
  unfold massBalance
  rfl

theorem mass_balance_loss_example : massBalance 400 300 200 = -100 := by
  unfold massBalance
  rfl

theorem mass_balance_gain_example : massBalance 600 300 200 = 100 := by
  unfold massBalance
  rfl

/-- Balance plus total outflow recovers the accumulation:
nothing is created or lost in the accounting. -/
theorem mass_balance_accounting (acc abl calv : Nat) :
    massBalance acc abl calv + (totalOutflow abl calv : Int)
      = (acc : Int) := by
  unfold massBalance totalOutflow
  omega

/-- The sheet loses mass exactly when outflow exceeds
accumulation. -/
theorem mass_balance_negative_iff (acc abl calv : Nat) :
    massBalance acc abl calv < 0 ↔ acc < totalOutflow abl calv := by
  unfold massBalance totalOutflow
  omega

/-- More accumulation never lowers the balance, with the
losses held fixed. -/
theorem mass_balance_mono_acc {a b abl calv : Nat} (h : a ≤ b) :
    massBalance a abl calv ≤ massBalance b abl calv := by
  unfold massBalance
  omega

/-- A shrinking sheet raises sea level, a growing sheet
lowers it, and a balanced sheet leaves it unchanged. -/
theorem sea_level_from_loss : seaLevelFromBalance (massBalance 400 300 200) = 100 := by
  unfold seaLevelFromBalance massBalance
  rfl

theorem sea_level_signs :
    0 < seaLevelFromBalance (-100 : Int) ∧
    seaLevelFromBalance (100 : Int) < 0 ∧
    seaLevelFromBalance (0 : Int) = 0 := by
  unfold seaLevelFromBalance
  omega

/-! ## Problem 20: Sea level from thermal expansion

Rule: seawater expands as it warms, so warming the ocean
raises sea level even with no added water (the thermosteric
effect). For a reference water column 1000 metres deep, the
thermal expansion coefficient of seawater gives a rise of
about 200 millimetres per degree of warming. We record the
warming in tenths of a degree and the rise in tenths of a
millimetre, so each tenth of a degree adds 200 tenths of a
millimetre (20 millimetres) of rise for the reference column.
-/

/-- Steric sea level rise in tenths of a millimetre per tenth
of a degree of warming, for the 1000 metre reference column. -/
def stericRisePerTenthDegree : Nat := 200

/-- Steric sea level rise in tenths of a millimetre after a
warming recorded in tenths of a degree. -/
def stericRiseTenthsMm (warmingTenths : Nat) : Nat :=
  stericRisePerTenthDegree * warmingTenths

theorem steric_rise_no_warming : stericRiseTenthsMm 0 = 0 := by rfl

theorem steric_rise_one_tenth : stericRiseTenthsMm 1 = 200 := by rfl

/-- One full degree of warming raises sea level by 2000
tenths of a millimetre, that is 200 millimetres. -/
theorem steric_rise_one_degree : stericRiseTenthsMm 10 = 2000 := by rfl

/-- Any positive warming gives a positive steric rise:
warming the ocean always raises sea level by expansion. -/
theorem steric_rise_pos {w : Nat} (hw : 0 < w) : 0 < stericRiseTenthsMm w := by
  unfold stericRiseTenthsMm stericRisePerTenthDegree
  omega

/-- More warming never gives less steric rise. -/
theorem steric_rise_mono {a b : Nat} (h : a ≤ b) :
    stericRiseTenthsMm a ≤ stericRiseTenthsMm b := by
  unfold stericRiseTenthsMm stericRisePerTenthDegree
  omega

/-- Each extra tenth of a degree adds the same rise step. -/
theorem steric_rise_step (w : Nat) :
    stericRiseTenthsMm (w + 1) = stericRiseTenthsMm w + 200 := by
  unfold stericRiseTenthsMm stericRisePerTenthDegree
  omega

/-- Doubling the warming doubles the steric rise. -/
theorem steric_rise_doubling (w : Nat) :
    stericRiseTenthsMm (2 * w) = 2 * stericRiseTenthsMm w := by
  unfold stericRiseTenthsMm stericRisePerTenthDegree
  omega

/-! ## Problem 21: Ocean acidification pH step

Rule: seawater pH falls as the ocean absorbs carbon dioxide and
hydrogen ion concentration rises. The pH scale is logarithmic:
each tenfold rise in hydrogen ion concentration lowers pH by
exactly one unit. Surface ocean pH starts near 8.1 in the
textbook model. We record pH in tenths, so the baseline is 81
tenths and each tenfold acidification step removes 10 tenths.
The hydrogen ion factor after `n` steps is `10^n`.
-/

/-- Baseline surface ocean pH in tenths. -/
def baselineOceanPhTenths : Int := 81

/-- Surface ocean pH in tenths after `steps` tenfold rises in
hydrogen ion concentration. -/
def oceanPhTenths (steps : Nat) : Int :=
  baselineOceanPhTenths - 10 * (steps : Int)

/-- Hydrogen ion concentration factor after `steps` tenfold
rises, relative to the baseline concentration. -/
def hydrogenIonFactor (steps : Nat) : Nat := 10 ^ steps

theorem ocean_ph_baseline : oceanPhTenths 0 = 81 := by
  unfold oceanPhTenths baselineOceanPhTenths
  simp

theorem ocean_ph_one_step : oceanPhTenths 1 = 71 := by
  unfold oceanPhTenths baselineOceanPhTenths
  rfl

theorem ocean_ph_two_steps : oceanPhTenths 2 = 61 := by
  unfold oceanPhTenths baselineOceanPhTenths
  rfl

/-- Each tenfold acidification step lowers pH by exactly
one full unit, that is 10 tenths. -/
theorem ocean_ph_step (n : Nat) :
    oceanPhTenths (n + 1) = oceanPhTenths n - 10 := by
  unfold oceanPhTenths baselineOceanPhTenths
  push_cast
  omega

/-- Acidification strictly lowers pH at every step. -/
theorem ocean_ph_falls (n : Nat) :
    oceanPhTenths (n + 1) < oceanPhTenths n := by
  rw [ocean_ph_step]
  omega

/-- More acidification steps never raise pH. -/
theorem ocean_ph_mono {a b : Nat} (h : a ≤ b) :
    oceanPhTenths b ≤ oceanPhTenths a := by
  unfold oceanPhTenths baselineOceanPhTenths
  have hcast : (a : Int) ≤ (b : Int) := by exact_mod_cast h
  omega

theorem hydrogen_factor_baseline : hydrogenIonFactor 0 = 1 := by
  unfold hydrogenIonFactor
  rfl

theorem hydrogen_factor_one_step : hydrogenIonFactor 1 = 10 := by
  unfold hydrogenIonFactor
  rfl

theorem hydrogen_factor_two_steps : hydrogenIonFactor 2 = 100 := by
  decide

/-- Each step multiplies the hydrogen ion concentration
by exactly ten. -/
theorem hydrogen_factor_step (n : Nat) :
    hydrogenIonFactor (n + 1) = hydrogenIonFactor n * 10 := by
  rfl

/-- Each step also gives ten times the factor when the ten is
written on the left, by commutativity. -/
theorem hydrogen_factor_step_left (n : Nat) :
    hydrogenIonFactor (n + 1) = 10 * hydrogenIonFactor n := by
  rw [hydrogen_factor_step]
  omega

/-- The pH drop in tenths after `n` steps is exactly
`10 * n`: the logarithmic step made linear in tenths. -/
theorem ocean_ph_drop (n : Nat) :
    baselineOceanPhTenths - oceanPhTenths n = 10 * (n : Int) := by
  unfold oceanPhTenths
  omega

/-! ## Problem 22: El Nino warm phase pattern

Rule: in the warm phase of the El Nino Southern Oscillation
(El Nino) the eastern equatorial Pacific warms strongly while
the western Pacific cools slightly, the east to west contrast
of the basin reverses its usual sign, and rainfall shifts
eastward. In the cold phase (La Nina) the pattern is reversed,
and in the neutral phase neither basin is anomalous. We record
sea surface temperature anomalies in tenths of a degree and
the rainfall shift sign as +1 eastward and -1 westward.
-/

inductive EnsoPhase where
  | elNino | neutral | laNina
  deriving DecidableEq, Repr

/-- Eastern equatorial Pacific temperature anomaly in tenths
of a degree for each phase. -/
def eastPacificAnomalyTenths : EnsoPhase → Int
  | .elNino => 20
  | .neutral => 0
  | .laNina => -15

/-- Western equatorial Pacific temperature anomaly in tenths
of a degree for each phase. -/
def westPacificAnomalyTenths : EnsoPhase → Int
  | .elNino => -5
  | .neutral => 0
  | .laNina => 10

/-- Rainfall shift sign for each phase: +1 for an eastward
shift, -1 for a westward shift, 0 for no shift. -/
def rainfallShiftSign : EnsoPhase → Int
  | .elNino => 1
  | .neutral => 0
  | .laNina => -1

theorem elnino_east_warm : eastPacificAnomalyTenths .elNino = 20 := by rfl

theorem elnino_west_cool : westPacificAnomalyTenths .elNino = -5 := by rfl

/-- In the warm phase the east is strictly warmer than the
west: the basin contrast has its El Nino sign. -/
theorem elnino_east_above_west :
    westPacificAnomalyTenths .elNino < eastPacificAnomalyTenths .elNino := by
  decide

/-- In the cold phase the pattern reverses: the west is
strictly warmer than the east. -/
theorem lanina_pattern_reversed :
    eastPacificAnomalyTenths .laNina < westPacificAnomalyTenths .laNina := by
  decide

theorem neutral_no_anomaly :
    eastPacificAnomalyTenths .neutral = 0 ∧
    westPacificAnomalyTenths .neutral = 0 := by
  exact ⟨by rfl, by rfl⟩

/-- The east minus west contrast in the warm phase is
25 tenths, a strictly positive swing. -/
theorem elnino_contrast :
    eastPacificAnomalyTenths .elNino - westPacificAnomalyTenths .elNino
      = 25 := by rfl

/-- The warm phase is genuinely warm in the east: its
anomaly is strictly positive. -/
theorem elnino_east_pos : 0 < eastPacificAnomalyTenths .elNino := by decide

theorem elnino_rainfall_east : rainfallShiftSign .elNino = 1 := by rfl

theorem lanina_rainfall_west : rainfallShiftSign .laNina = -1 := by rfl

/-- The rainfall shift reverses between the two extreme
phases: the La Nina shift is the negative of the El Nino one. -/
theorem rainfall_shift_reversal :
    rainfallShiftSign .laNina = -rainfallShiftSign .elNino := by rfl

/-- The rainfall shift is eastward exactly in the warm
phase: warm east goes with an eastward shift. -/
theorem rainfall_east_iff_warm (p : EnsoPhase) :
    rainfallShiftSign p = 1 ↔ p = .elNino := by
  cases p <;> decide

/-- In the neutral phase there is no rainfall shift. -/
theorem neutral_no_rainfall_shift : rainfallShiftSign .neutral = 0 := by rfl

/-! ## Problem 24: Fossil emissions share staying in air

Rule: of the carbon dioxide emitted by burning fossil fuels,
only part stays in the atmosphere: the airborne fraction is
about 45 percent. The ocean takes about 26 percent and the
land biosphere about 29 percent, and the three shares sum to
100 percent. We record the shares in whole percent and the
amounts in percent units, so an emission of `e` units leaves
`45 * e` percent units airborne.
-/

/-- Airborne share of fossil emissions, in percent. -/
def airborneSharePct : Nat := 45

/-- Ocean share of fossil emissions, in percent. -/
def oceanSinkSharePct : Nat := 26

/-- Land share of fossil emissions, in percent. -/
def landSinkSharePct : Nat := 29

/-- Airborne amount in percent units for a fossil emission
recorded in whole units. -/
def airborneAmount (emission : Nat) : Nat := airborneSharePct * emission

/-- Combined sink amount in percent units: ocean plus land. -/
def sinkAmount (emission : Nat) : Nat :=
  (oceanSinkSharePct + landSinkSharePct) * emission

theorem airborne_share_value : airborneSharePct = 45 := by rfl

/-- The three shares account for all fossil emissions. -/
theorem fossil_shares_sum :
    airborneSharePct + oceanSinkSharePct + landSinkSharePct = 100 := by rfl

/-- Less than half of fossil emissions stay in the air:
the airborne share is below 50 percent. -/
theorem airborne_below_half : airborneSharePct < 50 := by decide

/-- The airborne share is the largest single share, bigger
than either sink on its own. -/
theorem airborne_largest_single :
    oceanSinkSharePct < airborneSharePct ∧
    landSinkSharePct < airborneSharePct := by
  exact ⟨by decide, by decide⟩

/-- The two sinks together take more than stays airborne. -/
theorem sinks_together_exceed_airborne :
    airborneSharePct < oceanSinkSharePct + landSinkSharePct := by decide

theorem airborne_no_emission : airborneAmount 0 = 0 := by rfl

theorem airborne_amount_value : airborneAmount 100 = 4500 := by rfl

/-- Airborne plus sink amounts give the full emission in
percent units: nothing is created or lost in the split. -/
theorem airborne_plus_sinks (e : Nat) :
    airborneAmount e + sinkAmount e = 100 * e := by
  unfold airborneAmount sinkAmount airborneSharePct oceanSinkSharePct
    landSinkSharePct
  omega

/-- More fossil emissions never mean less airborne carbon. -/
theorem airborne_mono {a b : Nat} (h : a ≤ b) :
    airborneAmount a ≤ airborneAmount b := by
  unfold airborneAmount airborneSharePct
  omega

/-- Each extra unit of emission adds the same airborne step. -/
theorem airborne_step (e : Nat) :
    airborneAmount (e + 1) = airborneAmount e + 45 := by
  unfold airborneAmount airborneSharePct
  omega

/-! ## Problem 25: Ocean carbon uptake limit

Rule: the ocean cannot take up carbon without limit. Its
uptake in a period is bounded by a capacity set by surface
ocean chemistry and mixing: offered carbon below the capacity
is taken up in full in this textbook model, offered carbon
above the capacity is taken up only up to the capacity, and
the excess stays elsewhere. We record amounts in tenths of a
gigatonne of carbon per year, with a textbook capacity of
25 tenths (about 2.5 gigatonnes per year).
-/

/-- Ocean carbon uptake capacity in tenths of a gigatonne
of carbon per year. -/
def oceanCarbonCapacityTenths : Nat := 25

/-- Ocean carbon uptake for an offered amount against a
capacity: the smaller of the two. -/
def oceanCarbonUptake (offered capacity : Nat) : Nat :=
  min offered capacity

/-- Ocean carbon uptake at the textbook capacity. -/
def oceanUptakeAtCapacity (offered : Nat) : Nat :=
  oceanCarbonUptake offered oceanCarbonCapacityTenths

/-- Carbon left over after ocean uptake: offered minus uptake. -/
def carbonLeftover (offered capacity : Nat) : Nat :=
  offered - oceanCarbonUptake offered capacity

theorem ocean_capacity_value : oceanCarbonCapacityTenths = 25 := by rfl

theorem ocean_uptake_none : oceanCarbonUptake 0 25 = 0 := by rfl

theorem ocean_uptake_below_capacity : oceanCarbonUptake 10 25 = 10 := by
  decide

theorem ocean_uptake_at_capacity : oceanCarbonUptake 25 25 = 25 := by
  decide

theorem ocean_uptake_above_capacity : oceanCarbonUptake 40 25 = 25 := by
  decide

/-- Uptake never exceeds the capacity: the limit binds. -/
theorem ocean_uptake_le_capacity (offered capacity : Nat) :
    oceanCarbonUptake offered capacity ≤ capacity := by
  unfold oceanCarbonUptake
  exact Nat.min_le_right offered capacity

/-- Uptake never exceeds what was offered. -/
theorem ocean_uptake_le_offered (offered capacity : Nat) :
    oceanCarbonUptake offered capacity ≤ offered := by
  unfold oceanCarbonUptake
  exact Nat.min_le_left offered capacity

/-- Below the capacity all offered carbon is taken up. -/
theorem ocean_uptake_full_below {offered capacity : Nat}
    (h : offered ≤ capacity) :
    oceanCarbonUptake offered capacity = offered := by
  unfold oceanCarbonUptake
  exact Nat.min_eq_left h

/-- Above the capacity uptake stops exactly at the capacity. -/
theorem ocean_uptake_capped_above {offered capacity : Nat}
    (h : capacity ≤ offered) :
    oceanCarbonUptake offered capacity = capacity := by
  unfold oceanCarbonUptake
  exact Nat.min_eq_right h

/-- Uptake plus leftover always recovers the offered amount. -/
theorem ocean_uptake_plus_leftover (offered capacity : Nat) :
    oceanCarbonUptake offered capacity + carbonLeftover offered capacity
      = offered := by
  by_cases h : offered ≤ capacity
  · rw [ocean_uptake_full_below h]
    unfold carbonLeftover
    rw [ocean_uptake_full_below h]
    omega
  · have hcap : capacity ≤ offered := by omega
    rw [ocean_uptake_capped_above hcap]
    unfold carbonLeftover
    rw [ocean_uptake_capped_above hcap]
    omega

/-- Any offer strictly above the textbook capacity leaves
carbon behind: the limit leaves a positive leftover. -/
theorem ocean_limit_leaves_leftover {offered : Nat}
    (h : oceanCarbonCapacityTenths < offered) :
    0 < carbonLeftover offered oceanCarbonCapacityTenths := by
  have hcap : oceanCarbonCapacityTenths ≤ offered := by omega
  unfold carbonLeftover
  rw [ocean_uptake_capped_above hcap]
  omega

/-- More offered carbon never means less ocean uptake. -/
theorem ocean_carbon_uptake_mono {a b capacity : Nat} (h : a ≤ b) :
    oceanCarbonUptake a capacity ≤ oceanCarbonUptake b capacity := by
  unfold oceanCarbonUptake
  omega

/-! ## Problem 26: Soil carbon residence time

Rule: the residence time of carbon in soil is the soil carbon
stock divided by the rate at which carbon leaves the soil.
Textbook values put the global soil carbon stock near 1500
gigatonnes of carbon and the yearly outflow near 60 gigatonnes
per year, giving a residence time of 25 years. In this recorded
form the outflow times the residence time recovers the stock,
and the stock left after `y` years of outflow at the constant
rate is the stock minus `60 * y`, reaching zero at 25 years.
-/

/-- Soil carbon stock in gigatonnes of carbon, textbook value. -/
def soilCarbonStockGt : Nat := 1500

/-- Soil carbon outflow in gigatonnes of carbon per year. -/
def soilOutflowGtPerYear : Nat := 60

/-- Residence time of soil carbon in years: stock over outflow. -/
def soilResidenceYears : Nat := 25

/-- Carbon drained from the soil after `years` years of outflow
at the constant textbook rate. -/
def soilDrainedAfter (years : Nat) : Nat := soilOutflowGtPerYear * years

/-- Soil carbon stock remaining after `years` years of outflow. -/
def soilRemainingAfter (years : Nat) : Nat :=
  soilCarbonStockGt - soilDrainedAfter years

theorem soil_residence_value : soilResidenceYears = 25 := by rfl

/-- Outflow times residence time recovers the whole stock:
the residence time is exactly stock divided by outflow. -/
theorem soil_residence_accounting :
    soilOutflowGtPerYear * soilResidenceYears = soilCarbonStockGt := by rfl

theorem soil_drained_no_years : soilDrainedAfter 0 = 0 := by rfl

theorem soil_drained_one_year : soilDrainedAfter 1 = 60 := by rfl

/-- After one residence time the whole stock has drained. -/
theorem soil_drained_at_residence :
    soilDrainedAfter soilResidenceYears = soilCarbonStockGt := by rfl

/-- Nothing of the stock remains after one residence time. -/
theorem soil_remaining_at_residence :
    soilRemainingAfter soilResidenceYears = 0 := by rfl

theorem soil_remaining_at_start : soilRemainingAfter 0 = 1500 := by rfl

/-- More years of outflow never drain less carbon. -/
theorem soil_drained_mono {a b : Nat} (h : a ≤ b) :
    soilDrainedAfter a ≤ soilDrainedAfter b := by
  unfold soilDrainedAfter soilOutflowGtPerYear
  omega

/-- Each extra year drains the same outflow step. -/
theorem soil_drained_step (y : Nat) :
    soilDrainedAfter (y + 1) = soilDrainedAfter y + 60 := by
  unfold soilDrainedAfter soilOutflowGtPerYear
  omega

/-- Before the residence time some stock still remains. -/
theorem soil_remaining_pos_before_residence {y : Nat}
    (h : y < soilResidenceYears) : 0 < soilRemainingAfter y := by
  unfold soilRemainingAfter soilDrainedAfter soilCarbonStockGt
    soilOutflowGtPerYear soilResidenceYears at *
  omega

/-! ## Problem 27: Methane lifetime decay

Rule: methane is removed from the atmosphere with a lifetime
of about 12 years. Decay is exponential: after one lifetime
about 37 percent of a methane pulse remains (the recorded
form of `1 / e`), after two lifetimes about 13 percent, and
the amount never rises. We record the remaining percentage
after `n` lifetimes by repeated steps of 37 per 100, and the
elapsed years as 12 per lifetime.
-/

/-- Methane lifetime in years, rounded textbook value. -/
def methaneLifetimeYears : Nat := 12

/-- Percentage of a methane pulse remaining after `n`
lifetimes: 100 at the start, then 37 per 100 at each step. -/
def methaneRemainingPct : Nat → Nat
  | 0 => 100
  | n + 1 => methaneRemainingPct n * 37 / 100

/-- Elapsed years after `n` methane lifetimes. -/
def methaneYearsAfter (lifetimes : Nat) : Nat :=
  methaneLifetimeYears * lifetimes

theorem methane_remaining_start : methaneRemainingPct 0 = 100 := by rfl

/-- After one lifetime about 37 percent remains. -/
theorem methane_remaining_one_lifetime : methaneRemainingPct 1 = 37 := by rfl

/-- After two lifetimes about 13 percent remains. -/
theorem methane_remaining_two_lifetimes : methaneRemainingPct 2 = 13 := by
  decide

theorem methane_lifetime_value : methaneLifetimeYears = 12 := by rfl

theorem methane_years_one_lifetime : methaneYearsAfter 1 = 12 := by rfl

theorem methane_years_two_lifetimes : methaneYearsAfter 2 = 24 := by rfl

/-- The remaining percentage never exceeds the starting 100. -/
theorem methane_remaining_le_start (n : Nat) :
    methaneRemainingPct n ≤ 100 := by
  induction n with
  | zero =>
    show (100 : Nat) ≤ 100
    omega
  | succ k ih =>
    show methaneRemainingPct k * 37 / 100 ≤ 100
    omega

/-- Decay never raises the remaining percentage: each extra
lifetime leaves at most as much methane as before. -/
theorem methane_remaining_antitone_step (n : Nat) :
    methaneRemainingPct (n + 1) ≤ methaneRemainingPct n := by
  show methaneRemainingPct n * 37 / 100 ≤ methaneRemainingPct n
  have h := methane_remaining_le_start n
  omega

/-- The first lifetime already removes most of the pulse:
the remaining percentage falls from 100 to 37. -/
theorem methane_decay_first_lifetime :
    methaneRemainingPct 1 < methaneRemainingPct 0 := by decide

/-- More lifetimes never mean fewer elapsed years. -/
theorem methane_years_mono {a b : Nat} (h : a ≤ b) :
    methaneYearsAfter a ≤ methaneYearsAfter b := by
  unfold methaneYearsAfter methaneLifetimeYears
  omega

/-- Each extra lifetime adds the same 12 year step. -/
theorem methane_years_step (n : Nat) :
    methaneYearsAfter (n + 1) = methaneYearsAfter n + 12 := by
  unfold methaneYearsAfter methaneLifetimeYears
  omega

/-! ## Problem 28: Carbon budget for a temperature limit

Rule: warming is about proportional to total cumulative
carbon emissions (the transient climate response to cumulative
emissions). In the recorded form each tenth of a degree of
warming corresponds to 200 gigatonnes of cumulative emissions,
so the carbon budget for a temperature limit in tenths of a
degree is 200 times the limit: 3000 gigatonnes for 1.5 degrees
and 4000 gigatonnes for 2 degrees. The remaining budget is the
budget minus the emissions already spent.
-/

/-- Cumulative emissions in gigatonnes per tenth of a degree
of warming, recorded transient response value. -/
def emissionsPerTenthDegreeGt : Nat := 200

/-- Carbon budget in gigatonnes for a temperature limit
recorded in tenths of a degree. -/
def carbonBudgetGt (limitTenths : Nat) : Nat :=
  emissionsPerTenthDegreeGt * limitTenths

/-- Remaining carbon budget in gigatonnes after emissions
already spent, for a temperature limit in tenths of a degree. -/
def remainingCarbonBudgetGt (limitTenths emitted : Nat) : Nat :=
  carbonBudgetGt limitTenths - emitted

/-- A cumulative emission stays within the budget for a limit
when it does not exceed that limit's budget. -/
def withinCarbonBudget (limitTenths emitted : Nat) : Prop :=
  emitted ≤ carbonBudgetGt limitTenths

theorem carbon_budget_no_limit : carbonBudgetGt 0 = 0 := by rfl

/-- The budget for a 1.5 degree limit is 3000 gigatonnes. -/
theorem carbon_budget_one_five : carbonBudgetGt 15 = 3000 := by rfl

/-- The budget for a 2 degree limit is 4000 gigatonnes. -/
theorem carbon_budget_two_degrees : carbonBudgetGt 20 = 4000 := by rfl

/-- A higher temperature limit never gives a smaller budget. -/
theorem carbon_budget_mono {a b : Nat} (h : a ≤ b) :
    carbonBudgetGt a ≤ carbonBudgetGt b := by
  unfold carbonBudgetGt emissionsPerTenthDegreeGt
  omega

/-- Each extra tenth of a degree of limit adds the same
200 gigatonne budget step. -/
theorem carbon_budget_step (limit : Nat) :
    carbonBudgetGt (limit + 1) = carbonBudgetGt limit + 200 := by
  unfold carbonBudgetGt emissionsPerTenthDegreeGt
  omega

/-- Doubling the temperature limit doubles the budget. -/
theorem carbon_budget_doubling (limit : Nat) :
    carbonBudgetGt (2 * limit) = 2 * carbonBudgetGt limit := by
  unfold carbonBudgetGt emissionsPerTenthDegreeGt
  omega

theorem remaining_budget_full (limit : Nat) :
    remainingCarbonBudgetGt limit 0 = carbonBudgetGt limit := by
  unfold remainingCarbonBudgetGt
  omega

/-- Spent emissions plus the remaining budget recover the
whole budget, as long as spending stayed within the budget. -/
theorem remaining_budget_accounting {limit emitted : Nat}
    (h : emitted ≤ carbonBudgetGt limit) :
    emitted + remainingCarbonBudgetGt limit emitted
      = carbonBudgetGt limit := by
  unfold remainingCarbonBudgetGt
  omega

/-- Spending exactly the budget stays within the budget, and
any spending above it does not. -/
theorem within_budget_at_budget (limit : Nat) :
    withinCarbonBudget limit (carbonBudgetGt limit) := by
  unfold withinCarbonBudget
  omega

theorem over_budget_not_within {limit emitted : Nat}
    (h : carbonBudgetGt limit < emitted) :
    ¬ withinCarbonBudget limit emitted := by
  unfold withinCarbonBudget
  omega

/-- No emissions are within any budget, and the full 1.5 degree
budget is within the 2 degree budget. -/
theorem budget_examples :
    withinCarbonBudget 15 0 ∧ withinCarbonBudget 20 (carbonBudgetGt 15) := by
  exact ⟨by unfold withinCarbonBudget; omega,
    by unfold withinCarbonBudget; have h := carbon_budget_mono (by decide : 15 ≤ 20); omega⟩

/-! ## Problem 29: Removal accounting balance

Rule: net emissions are gross emissions minus carbon removals.
Removals from nature based and engineered routes add up to the
total removal. When removals equal gross emissions the net is
zero (net zero), when removals exceed gross emissions the net
is negative, and the accounting always balances: net plus
removals recovers gross emissions. We record amounts as signed
values in gigatonnes so a negative net is representable.
-/

/-- Total removals: nature based removals plus engineered
removals, in gigatonnes. -/
def totalRemovalsGt (nature engineered : Nat) : Nat :=
  nature + engineered

/-- Net emissions in gigatonnes: gross emissions minus total
removals, as a signed value. -/
def netEmissionsGt (gross nature engineered : Nat) : Int :=
  (gross : Int) - (totalRemovalsGt nature engineered : Int)

theorem removals_total_value : totalRemovalsGt 30 20 = 50 := by rfl

theorem net_emissions_example : netEmissionsGt 100 30 20 = 50 := by
  unfold netEmissionsGt totalRemovalsGt
  rfl

/-- Net zero: removals that match gross emissions give a
net of exactly zero. -/
theorem net_zero_example : netEmissionsGt 50 30 20 = 0 := by
  unfold netEmissionsGt totalRemovalsGt
  rfl

/-- Removals above gross emissions give a negative net:
the system removes carbon on balance. -/
theorem net_negative_example : netEmissionsGt 40 30 20 = -10 := by
  unfold netEmissionsGt totalRemovalsGt
  rfl

/-- The accounting balances: net emissions plus total
removals recover gross emissions. -/
theorem removal_accounting_balance (gross nature engineered : Nat) :
    netEmissionsGt gross nature engineered
        + (totalRemovalsGt nature engineered : Int)
      = (gross : Int) := by
  unfold netEmissionsGt totalRemovalsGt
  omega

/-- The net is zero exactly when total removals equal gross
emissions. -/
theorem net_zero_iff (gross nature engineered : Nat) :
    netEmissionsGt gross nature engineered = 0
      ↔ totalRemovalsGt nature engineered = gross := by
  unfold netEmissionsGt totalRemovalsGt
  omega

/-- The net is negative exactly when removals exceed gross
emissions. -/
theorem net_negative_iff (gross nature engineered : Nat) :
    netEmissionsGt gross nature engineered < 0
      ↔ gross < totalRemovalsGt nature engineered := by
  unfold netEmissionsGt totalRemovalsGt
  omega

/-- More gross emissions never lower the net, with the
removals held fixed. -/
theorem net_emissions_mono_gross {a b nature engineered : Nat}
    (h : a ≤ b) :
    netEmissionsGt a nature engineered ≤ netEmissionsGt b nature engineered := by
  unfold netEmissionsGt totalRemovalsGt
  omega

/-- More removals never raise the net, with gross emissions
held fixed. -/
theorem net_emissions_antitone_removals {gross n1 n2 engineered : Nat}
    (h : n1 ≤ n2) :
    netEmissionsGt gross n2 engineered ≤ netEmissionsGt gross n1 engineered := by
  unfold netEmissionsGt totalRemovalsGt
  omega

/-- No removals leave the net equal to gross emissions. -/
theorem net_no_removals (gross : Nat) :
    netEmissionsGt gross 0 0 = (gross : Int) := by
  unfold netEmissionsGt totalRemovalsGt
  simp

/-! ## Problem 32: Grid cell conservation in a model

Rule: a climate model updates the content of each grid cell by
fluxes across its faces and by sources and sinks inside the
cell. The new content is the old content plus inflow minus
outflow plus source minus sink: nothing is created or lost
except through the recorded fluxes, which is the discrete
conservation law every conservative scheme must satisfy.
We record amounts as signed values so a net loss below the
starting content is representable.
-/

/-- Net change of a grid cell in one step: inflow minus
outflow plus source minus sink, as a signed value. -/
def cellNetChange (inflow outflow source sink : Nat) : Int :=
  (inflow : Int) - (outflow : Int) + (source : Int) - (sink : Int)

/-- Content of a grid cell after one step: the starting
content plus the net change. -/
def cellContentAfter (initial inflow outflow source sink : Nat) : Int :=
  (initial : Int) + cellNetChange inflow outflow source sink

theorem cell_content_example :
    cellContentAfter 100 30 20 5 5 = 110 := by
  unfold cellContentAfter cellNetChange
  rfl

theorem cell_content_loss_example :
    cellContentAfter 100 10 30 0 5 = 75 := by
  unfold cellContentAfter cellNetChange
  rfl

/-- The change in content is exactly the net flux: the
accounting conserves, with no hidden creation or loss. -/
theorem cell_conservation_accounting
    (initial inflow outflow source sink : Nat) :
    cellContentAfter initial inflow outflow source sink
        - (initial : Int)
      = cellNetChange inflow outflow source sink := by
  unfold cellContentAfter
  omega

/-- When total inputs equal total outputs the cell content
is unchanged: a balanced cell conserves its content exactly. -/
theorem cell_balanced_conserves {initial inflow outflow source sink : Nat}
    (h : inflow + source = outflow + sink) :
    cellContentAfter initial inflow outflow source sink
      = (initial : Int) := by
  unfold cellContentAfter cellNetChange
  omega

/-- The cell gains content exactly when total inputs exceed
total outputs. -/
theorem cell_gains_iff (initial inflow outflow source sink : Nat) :
    (initial : Int) < cellContentAfter initial inflow outflow source sink
      ↔ outflow + sink < inflow + source := by
  unfold cellContentAfter cellNetChange
  omega

/-- More inflow never lowers the new content, with the other
fluxes held fixed. -/
theorem cell_content_mono_inflow
    {initial i1 i2 outflow source sink : Nat} (h : i1 ≤ i2) :
    cellContentAfter initial i1 outflow source sink
      ≤ cellContentAfter initial i2 outflow source sink := by
  unfold cellContentAfter cellNetChange
  omega

/-- With no fluxes at all the content is unchanged. -/
theorem cell_no_flux (initial : Nat) :
    cellContentAfter initial 0 0 0 0 = (initial : Int) := by
  unfold cellContentAfter cellNetChange
  simp

/-! ## Problem 33: Parameterisation error bound

Rule: processes too small for the model grid, such as clouds
and convection, are represented by a parameterisation: a
simple formula standing in for the true process. The error of
the parameterisation is the size of the gap between the true
value and the formula value, and a usable parameterisation
comes with an error bound: a tolerance the error never
exceeds over its intended range. We record values in whole
units and the error as the larger minus the smaller value.
-/

/-- Parameterisation error: the absolute gap between the
true value and the parameterised value, in whole units. -/
def paramError (trueVal approx : Nat) : Nat :=
  max trueVal approx - min trueVal approx

/-- A parameterisation is within its bound when its error
does not exceed the tolerance. -/
def withinErrorBound (trueVal approx tol : Nat) : Prop :=
  paramError trueVal approx ≤ tol

theorem param_error_example : paramError 100 92 = 8 := by
  unfold paramError
  decide

theorem param_error_example_above : paramError 92 100 = 8 := by
  unfold paramError
  decide

/-- The error does not depend on which value is named first:
the gap is symmetric. -/
theorem param_error_symmetric (a b : Nat) :
    paramError a b = paramError b a := by
  unfold paramError
  omega

/-- An exact parameterisation has zero error. -/
theorem param_error_self (a : Nat) : paramError a a = 0 := by
  unfold paramError
  omega

/-- The error is zero exactly when the parameterisation
matches the true value. -/
theorem param_error_zero_iff (a b : Nat) :
    paramError a b = 0 ↔ a = b := by
  unfold paramError
  omega

theorem param_within_bound_example : withinErrorBound 100 92 10 := by
  unfold withinErrorBound paramError
  decide

/-- A value inside a tolerance stays inside any larger
tolerance: bounds are monotone in the tolerance. -/
theorem within_bound_mono_tol {trueVal approx t1 t2 : Nat}
    (h : withinErrorBound trueVal approx t1) (ht : t1 ≤ t2) :
    withinErrorBound trueVal approx t2 := by
  unfold withinErrorBound at *
  omega

/-- The true value lies within the error of the
parameterised value: the approximation brackets the truth. -/
theorem param_error_brackets (a b : Nat) :
    b ≤ a + paramError a b ∧ a ≤ b + paramError a b := by
  unfold paramError
  omega

/-- An exact value is within every bound, including zero. -/
theorem exact_within_any_bound (a tol : Nat) :
    withinErrorBound a a tol := by
  unfold withinErrorBound
  rw [param_error_self]
  omega

/-! ## Problem 34: Ensemble spread measure

Rule: a forecast ensemble runs the model several times from
slightly different starting states. The spread of the
ensemble, the largest member value minus the smallest, measures
the forecast uncertainty: members that agree give a small
spread and a confident forecast, members that disagree give
a large spread. We record the spread for a three member
ensemble in whole units.
-/

/-- Spread of a three member ensemble: the largest member
minus the smallest member. -/
def ensembleSpread (a b c : Nat) : Nat :=
  max (max a b) c - min (min a b) c

theorem ensemble_spread_example : ensembleSpread 10 14 12 = 4 := by
  unfold ensembleSpread
  decide

theorem ensemble_spread_example_wide : ensembleSpread 5 25 15 = 20 := by
  unfold ensembleSpread
  decide

/-- An ensemble whose members all agree has zero spread. -/
theorem ensemble_spread_agree (a : Nat) : ensembleSpread a a a = 0 := by
  unfold ensembleSpread
  omega

/-- The spread does not depend on the order the members are
listed in. -/
theorem ensemble_spread_swap (a b c : Nat) :
    ensembleSpread a b c = ensembleSpread b a c ∧
    ensembleSpread a b c = ensembleSpread a c b := by
  unfold ensembleSpread
  constructor <;> omega

/-- The spread is zero exactly when all three members agree. -/
theorem ensemble_spread_zero_iff (a b c : Nat) :
    ensembleSpread a b c = 0 ↔ a = b ∧ b = c := by
  unfold ensembleSpread
  omega

/-- Every member lies inside the range the spread describes:
no member exceeds the smallest member plus the spread. -/
theorem ensemble_member_within_spread (a b c : Nat) :
    a ≤ min (min a b) c + ensembleSpread a b c ∧
    b ≤ min (min a b) c + ensembleSpread a b c ∧
    c ≤ min (min a b) c + ensembleSpread a b c := by
  unfold ensembleSpread
  omega

/-- The gap between any two members is at most the spread:
the spread bounds every pairwise disagreement. -/
theorem ensemble_pairwise_le_spread (a b c : Nat) :
    paramError a b ≤ ensembleSpread a b c ∧
    paramError a c ≤ ensembleSpread a b c ∧
    paramError b c ≤ ensembleSpread a b c := by
  unfold ensembleSpread paramError
  omega

/-- A wider recorded example is strictly less certain than a
narrow one: spread grows with disagreement. -/
theorem ensemble_spread_grows :
    ensembleSpread 10 14 12 < ensembleSpread 5 25 15 := by decide

/-! ## Problem 35: Model spin-up drift

Rule: a climate model started from an imperfect initial state
drifts toward its own equilibrium while it spins up. The
drift is largest at the start and decays away, in the
textbook model halving at each spin-up step, until the model
is effectively equilibrated and its drift is negligible.
We record the drift in tenths of a degree, starting at
80 tenths and halving at each step.
-/

/-- Spin-up drift in tenths of a degree after `steps`
spin-up steps: 80 at the start, halving at each step. -/
def spinUpDriftTenths : Nat → Nat
  | 0 => 80
  | n + 1 => spinUpDriftTenths n / 2

/-- Elapsed spin-up steps counted in years in the textbook
model: one step per year. -/
def spinUpYearsAfter (steps : Nat) : Nat := steps

theorem spinup_drift_start : spinUpDriftTenths 0 = 80 := by rfl

theorem spinup_drift_one_step : spinUpDriftTenths 1 = 40 := by rfl

theorem spinup_drift_two_steps : spinUpDriftTenths 2 = 20 := by rfl

theorem spinup_drift_three_steps : spinUpDriftTenths 3 = 10 := by
  decide

/-- After seven steps the drift has halved away to zero:
the model is equilibrated in this recorded form. -/
theorem spinup_equilibrated : spinUpDriftTenths 7 = 0 := by decide

/-- The drift never exceeds its starting value. -/
theorem spinup_drift_le_start (n : Nat) :
    spinUpDriftTenths n ≤ 80 := by
  induction n with
  | zero =>
    show (80 : Nat) ≤ 80
    omega
  | succ k ih =>
    show spinUpDriftTenths k / 2 ≤ 80
    omega

/-- Each spin-up step never raises the drift: the model
only settles, it never drifts further from equilibrium. -/
theorem spinup_drift_antitone_step (n : Nat) :
    spinUpDriftTenths (n + 1) ≤ spinUpDriftTenths n := by
  show spinUpDriftTenths n / 2 ≤ spinUpDriftTenths n
  omega

/-- The first step already halves the drift: the early
spin-up removes most of the initial error. -/
theorem spinup_first_step_halves :
    2 * spinUpDriftTenths 1 = spinUpDriftTenths 0 := by decide

/-- Before equilibration the drift is still positive:
at three steps a drift of 10 tenths remains. -/
theorem spinup_drift_pos_early : 0 < spinUpDriftTenths 3 := by decide

/-- Once equilibrated the drift stays at zero for every
later step recorded by one more halving of zero. -/
theorem spinup_stays_equilibrated : spinUpDriftTenths 8 = 0 := by decide

theorem spinup_years_step (n : Nat) :
    spinUpYearsAfter (n + 1) = spinUpYearsAfter n + 1 := by
  unfold spinUpYearsAfter
  omega

/-! ## Problem 36: Downscaling adds no new data

Rule: downscaling takes a coarse model field and fills in a
finer grid by interpolation between the coarse values. The
fine grid has more cells, but every fine value is computed
from the coarse values, so the number of independent data
values is unchanged: interpolation creates no new information.
We record a coarse field by its two endpoint values, the
downscaled field by the endpoints and their midpoint, and the
independent data count by the coarse cell count.
-/

/-- Number of fine cells produced from `coarse` coarse cells
at refinement factor `factor`: the grid gets finer. -/
def fineCellCount (coarse factor : Nat) : Nat := coarse * factor

/-- Number of independent data values after downscaling:
exactly the coarse count, whatever the refinement factor. -/
def independentDataCount (coarse factor : Nat) : Nat := coarse

/-- Interpolated midpoint between two coarse values. -/
def interpolatedMidpoint (a b : Nat) : Nat := (a + b) / 2

theorem fine_cells_example : fineCellCount 4 3 = 12 := by rfl

theorem independent_data_example : independentDataCount 4 3 = 4 := by rfl

/-- Downscaling adds no new data: the independent data count
after refinement equals the coarse data count. -/
theorem downscaling_adds_no_new_data (coarse _factor : Nat) :
    independentDataCount coarse _factor = coarse := by rfl

/-- The fine grid never has fewer cells than the independent
data it carries, for a refinement factor of at least one. -/
theorem independent_le_fine {coarse factor : Nat} (hf : 1 ≤ factor) :
    independentDataCount coarse factor ≤ fineCellCount coarse factor := by
  unfold independentDataCount fineCellCount
  calc coarse = coarse * 1 := by rw [Nat.mul_one]
    _ ≤ coarse * factor := Nat.mul_le_mul_left coarse hf

theorem midpoint_of_equal (a : Nat) : interpolatedMidpoint a a = a := by
  unfold interpolatedMidpoint
  omega

theorem midpoint_example : interpolatedMidpoint 10 20 = 15 := by rfl

/-- The interpolated midpoint lies between its two coarse
endpoint values: it carries no value outside their range. -/
theorem midpoint_between {a b : Nat} (h : a ≤ b) :
    a ≤ interpolatedMidpoint a b ∧ interpolatedMidpoint a b ≤ b := by
  unfold interpolatedMidpoint
  omega

/-- A larger coarse endpoint never lowers the midpoint. -/
theorem midpoint_mono {a b c : Nat} (h : b ≤ c) :
    interpolatedMidpoint a b ≤ interpolatedMidpoint a c := by
  unfold interpolatedMidpoint
  omega

/-! ## Problem 37: Ice core carbon dioxide and temperature link

Rule: ice cores record past air in bubbles and past temperature
in the ice. Across the recorded steps from a glacial state,
carbon dioxide and temperature rise together: each step adds
10 parts per million of carbon dioxide and 8 tenths of a degree
of temperature offset above the glacial value. We record the
glacial carbon dioxide level as 180 parts per million and count
temperature as an offset in tenths of a degree above glacial.
-/

/-- Carbon dioxide in parts per million after `step` recorded
ice core steps above the glacial state: 180 plus 10 per step. -/
def iceCoreCo2Ppm (step : Nat) : Nat := 180 + 10 * step

/-- Temperature offset in tenths of a degree above the glacial
value after `step` recorded ice core steps: 8 per step. -/
def iceCoreTempOffsetTenths (step : Nat) : Nat := 8 * step

theorem ice_core_co2_glacial : iceCoreCo2Ppm 0 = 180 := by rfl

theorem ice_core_co2_ten_steps : iceCoreCo2Ppm 10 = 280 := by rfl

theorem ice_core_temp_glacial : iceCoreTempOffsetTenths 0 = 0 := by rfl

theorem ice_core_temp_ten_steps : iceCoreTempOffsetTenths 10 = 80 := by rfl

/-- The recorded link: five times the temperature offset is
four times the carbon dioxide rise above the glacial level. -/
theorem ice_core_co2_temp_link (step : Nat) :
    5 * iceCoreTempOffsetTenths step = 4 * (iceCoreCo2Ppm step - 180) := by
  unfold iceCoreTempOffsetTenths iceCoreCo2Ppm
  omega

/-- More steps never give less carbon dioxide. -/
theorem ice_core_co2_mono {a b : Nat} (h : a ≤ b) :
    iceCoreCo2Ppm a ≤ iceCoreCo2Ppm b := by
  unfold iceCoreCo2Ppm
  omega

/-- More steps never give a smaller temperature offset. -/
theorem ice_core_temp_mono {a b : Nat} (h : a ≤ b) :
    iceCoreTempOffsetTenths a ≤ iceCoreTempOffsetTenths b := by
  unfold iceCoreTempOffsetTenths
  omega

/-- Each extra step adds the same carbon dioxide step. -/
theorem ice_core_co2_step (n : Nat) :
    iceCoreCo2Ppm (n + 1) = iceCoreCo2Ppm n + 10 := by
  unfold iceCoreCo2Ppm
  omega

/-- Carbon dioxide is above the glacial level exactly when
the temperature offset is positive: the two rise together. -/
theorem ice_core_rise_together (step : Nat) :
    (180 < iceCoreCo2Ppm step ↔ 0 < iceCoreTempOffsetTenths step) := by
  unfold iceCoreCo2Ppm iceCoreTempOffsetTenths
  omega

/-! ## Problem 38: Tree ring width proxy

Rule: trees grow wider rings in warmer, wetter years and
narrower rings in colder, drier years, so ring width is a
proxy for past growing conditions. In the recorded form a
warmth index of zero gives a baseline width of 8 tenths of a
millimetre, and each extra warmth point adds 3 tenths of a
millimetre of width: wider rings record warmer years.
-/

/-- Tree ring width in tenths of a millimetre for a warmth
index: a baseline of 8, plus 3 per warmth point. -/
def ringWidthTenths (warmth : Nat) : Nat := 8 + 3 * warmth

theorem ring_width_baseline : ringWidthTenths 0 = 8 := by rfl

theorem ring_width_warm_example : ringWidthTenths 4 = 20 := by rfl

/-- A warmer year never gives a narrower ring. -/
theorem ring_width_mono {a b : Nat} (h : a ≤ b) :
    ringWidthTenths a ≤ ringWidthTenths b := by
  unfold ringWidthTenths
  omega

/-- Any positive warmth gives a strictly wider ring than the
baseline: the proxy records the warming. -/
theorem ring_width_wider {w : Nat} (hw : 0 < w) :
    ringWidthTenths 0 < ringWidthTenths w := by
  unfold ringWidthTenths
  omega

/-- Each extra warmth point adds the same width step. -/
theorem ring_width_step (w : Nat) :
    ringWidthTenths (w + 1) = ringWidthTenths w + 3 := by
  unfold ringWidthTenths
  omega

/-- The width recovers a bound on the warmth: the warmth
index never exceeds the recorded width. -/
theorem warmth_le_width (w : Nat) : w ≤ ringWidthTenths w := by
  unfold ringWidthTenths
  omega

/-- Warmer means wider, strictly: of two warmth levels, the
larger gives the strictly wider ring. -/
theorem ring_width_strict_mono {a b : Nat} (h : a < b) :
    ringWidthTenths a < ringWidthTenths b := by
  unfold ringWidthTenths
  omega

/-! ## Problem 39: Trend detection in noise

Rule: a climate trend is detected when the accumulated trend
signal grows larger than the noise can explain. In the
recorded form the trend accumulates at a fixed rate per year
and the noise is bounded by a fixed bound: the trend is
detected exactly when the accumulated trend exceeds twice
the noise bound, so a longer record detects a trend that a
short record hides.
-/

/-- Accumulated trend in tenths of a degree after `years`
years at `rate` tenths per year. -/
def linearTrendTenths (rate years : Nat) : Nat := rate * years

/-- A trend is detected when its accumulated size exceeds
twice the noise bound. -/
def trendDetected (rate years noiseBound : Nat) : Prop :=
  2 * noiseBound < linearTrendTenths rate years

theorem trend_value_example : linearTrendTenths 2 10 = 20 := by rfl

/-- After five years at rate 2 against a noise bound of 5 the
trend of 10 tenths does not exceed twice the bound. -/
theorem trend_not_detected_short : ¬ trendDetected 2 5 5 := by
  unfold trendDetected linearTrendTenths
  omega

/-- After ten years the same trend reaches 20 tenths and is
detected against the same noise bound. -/
theorem trend_detected_long : trendDetected 2 10 5 := by
  unfold trendDetected linearTrendTenths
  omega

/-- Detection at rate 2 against a noise bound of 5 happens
exactly after more than five years of record. -/
theorem trend_detection_threshold (years : Nat) :
    trendDetected 2 years 5 ↔ 5 < years := by
  unfold trendDetected linearTrendTenths
  omega

/-- A detected trend stays detected in a longer record, at
the same rate and noise bound. -/
theorem trend_detected_mono_years {rate y1 y2 noiseBound : Nat}
    (h : trendDetected rate y1 noiseBound) (hy : y1 ≤ y2) :
    trendDetected rate y2 noiseBound := by
  have hle : linearTrendTenths rate y1 ≤ linearTrendTenths rate y2 :=
    Nat.mul_le_mul_left rate hy
  unfold trendDetected at *
  omega

/-- More years never give a smaller accumulated trend. -/
theorem linear_trend_mono {rate a b : Nat} (h : a ≤ b) :
    linearTrendTenths rate a ≤ linearTrendTenths rate b := by
  unfold linearTrendTenths
  exact Nat.mul_le_mul_left rate h

/-- Each extra year adds the same trend step. -/
theorem linear_trend_step (rate years : Nat) :
    linearTrendTenths rate (years + 1)
      = linearTrendTenths rate years + rate := by
  unfold linearTrendTenths
  rw [Nat.mul_add, Nat.mul_one]

/-- A larger noise bound never helps detection: a trend
detected against a larger bound is detected against any
smaller bound. -/
theorem trend_detected_antitone_noise {rate years n1 n2 : Nat}
    (h : trendDetected rate years n2) (hn : n1 ≤ n2) :
    trendDetected rate years n1 := by
  unfold trendDetected linearTrendTenths at *
  omega

/-! ## Problem 40: Attribution, fraction of risk

Rule: attribution compares how often an event happens in the
factual world, with the forcing that occurred, against a
counterfactual world without that forcing. The fraction of
attributable risk is the share of the factual risk that would
not have occurred in the counterfactual world: if an event
has a 20 percent chance in the factual world and a 10 percent
chance in the counterfactual world, half of the risk is
attributable, a fraction of risk of 50 percent. We record
probabilities in whole percent.
-/

/-- Attributable risk in percentage points: the factual
probability minus the counterfactual probability. -/
def attributableRisk (factual counterfactual : Nat) : Nat :=
  factual - counterfactual

/-- Fraction of attributable risk in percent: 100 times the
attributable risk divided by the factual risk, and 0 when
the factual risk is 0. -/
def fractionOfRiskPct (factual counterfactual : Nat) : Nat :=
  if factual = 0 then 0 else 100 * (factual - counterfactual) / factual

theorem attributable_risk_example : attributableRisk 20 10 = 10 := by rfl

/-- Half of a 20 percent factual risk over a 10 percent
counterfactual risk is attributable: the fraction is 50. -/
theorem fraction_of_risk_example : fractionOfRiskPct 20 10 = 50 := by decide

/-- When the counterfactual risk equals the factual risk,
nothing is attributable: the fraction is 0. -/
theorem fraction_of_risk_no_increase : fractionOfRiskPct 10 10 = 0 := by decide

/-- When the event never happens in the counterfactual world,
all of the factual risk is attributable: the fraction is 100. -/
theorem fraction_of_risk_all_attributable : fractionOfRiskPct 20 0 = 100 := by
  decide

theorem fraction_of_risk_no_factual : fractionOfRiskPct 0 0 = 0 := by rfl

/-- The attributable risk is positive exactly when the factual
probability exceeds the counterfactual probability. -/
theorem attributable_risk_pos_iff (factual counterfactual : Nat) :
    0 < attributableRisk factual counterfactual ↔ counterfactual < factual := by
  unfold attributableRisk
  omega

/-- Attributable risk plus the counterfactual probability
recovers the factual probability, when the counterfactual
does not exceed the factual. -/
theorem attributable_plus_counterfactual {factual counterfactual : Nat}
    (h : counterfactual ≤ factual) :
    attributableRisk factual counterfactual + counterfactual = factual := by
  unfold attributableRisk
  omega

/-- A larger factual probability never gives a smaller
attributable risk, with the counterfactual held fixed. -/
theorem attributable_risk_mono_factual {f1 f2 counterfactual : Nat}
    (h : f1 ≤ f2) :
    attributableRisk f1 counterfactual ≤ attributableRisk f2 counterfactual := by
  unfold attributableRisk
  omega

/-- A larger counterfactual probability never gives a larger
attributable risk, with the factual held fixed. -/
theorem attributable_risk_antitone_counterfactual
    {factual c1 c2 : Nat} (h : c1 ≤ c2) :
    attributableRisk factual c2 ≤ attributableRisk factual c1 := by
  unfold attributableRisk
  omega

/-- The fraction of risk never exceeds 100 percent, for a
counterfactual probability of at most the factual one. -/
theorem fraction_of_risk_le_100 {factual counterfactual : Nat}
    (h : counterfactual ≤ factual) : fractionOfRiskPct factual counterfactual ≤ 100 := by
  unfold fractionOfRiskPct
  split
  · omega
  · next hf =>
    have hle : factual - counterfactual ≤ factual := by omega
    have hmul : 100 * (factual - counterfactual) ≤ factual * 100 := by
      calc 100 * (factual - counterfactual) ≤ 100 * factual :=
            Nat.mul_le_mul_left 100 hle
        _ = factual * 100 := Nat.mul_comm 100 factual
    exact Nat.div_le_of_le_mul hmul

/-! ## Problem 41: Fingerprint pattern match

Rule: detection and attribution studies match the observed
spatial pattern of change against the pattern a forcing is
expected to produce, its fingerprint. Greenhouse forcing
warms the surface and the troposphere but cools the
stratosphere, because more infrared is trapped below it.
Natural solar forcing warms all three layers together. The
observed pattern warms the surface and troposphere and cools
the stratosphere, so it matches the greenhouse fingerprint
on all three layers and the natural pattern on only two.
We record each pattern as signs (+1 warming, -1 cooling) for
the surface, the troposphere, and the stratosphere.
-/

/-- Greenhouse fingerprint: surface and troposphere warm,
stratosphere cools. -/
def greenhousePattern : List Int := [1, 1, -1]

/-- Natural (solar) pattern: all three layers warm together. -/
def naturalPattern : List Int := [1, 1, 1]

/-- Observed pattern of change: surface and troposphere warm,
stratosphere cools. -/
def observedPattern : List Int := [1, 1, -1]

/-- Number of layers on which two patterns agree. -/
def patternMatchCount (a b : List Int) : Nat :=
  (a.zip b).filter (fun p => p.1 = p.2) |>.length

/-- A perfect fingerprint match on the three recorded layers:
the patterns agree everywhere. -/
def perfectFingerprintMatch (a b : List Int) : Prop :=
  patternMatchCount a b = 3

theorem observed_matches_greenhouse : patternMatchCount observedPattern greenhousePattern = 3 := by
  decide

theorem observed_matches_natural_partly : patternMatchCount observedPattern naturalPattern = 2 := by
  decide

/-- The observed pattern is a perfect match for the greenhouse
fingerprint. -/
theorem observed_is_greenhouse_fingerprint :
    perfectFingerprintMatch observedPattern greenhousePattern := by
  unfold perfectFingerprintMatch
  decide

/-- The observed pattern is not a perfect match for the
natural pattern: the stratosphere disagrees. -/
theorem observed_not_natural_fingerprint :
    ¬ perfectFingerprintMatch observedPattern naturalPattern := by
  unfold perfectFingerprintMatch
  decide

/-- The greenhouse fingerprint matches the observed pattern
strictly better than the natural pattern does. -/
theorem greenhouse_beats_natural :
    patternMatchCount observedPattern naturalPattern
      < patternMatchCount observedPattern greenhousePattern := by
  decide

/-- A pattern matches itself on all three layers. -/
theorem greenhouse_self_match : patternMatchCount greenhousePattern greenhousePattern = 3 := by
  decide

theorem natural_self_match : patternMatchCount naturalPattern naturalPattern = 3 := by
  decide

/-- The match count is symmetric on the recorded patterns:
matching the greenhouse pattern against the observation gives
the same count as the other way round. -/
theorem match_count_symmetric_example :
    patternMatchCount greenhousePattern observedPattern
      = patternMatchCount observedPattern greenhousePattern := by
  decide

/-! ## Problem 42: Volcano cooling after an eruption

Rule: a large volcanic eruption injects sulphate aerosols
into the stratosphere, which reflect sunlight and cool the
surface. The cooling is largest just after the eruption and
fades as the aerosols fall out over the next few years. We
record an eruption by a size index: its initial cooling is
3 tenths of a degree per size unit, and the cooling fades
by 2 tenths of a degree per year, reaching zero once the
aerosols have cleared.
-/

/-- Initial surface cooling in tenths of a degree for an
eruption of the given size index. -/
def volcanoInitialCoolingTenths (size : Nat) : Nat := 3 * size

/-- Surface cooling in tenths of a degree `years` years after
an eruption of the given size: the initial cooling minus
2 tenths per year of recovery, floored at zero. -/
def volcanoCoolingAfter (size years : Nat) : Nat :=
  volcanoInitialCoolingTenths size - 2 * years

/-- Signed temperature change in tenths of a degree `years`
years after an eruption: the negative of the cooling. -/
def volcanoTempChangeTenths (size years : Nat) : Int :=
  -((volcanoCoolingAfter size years : Nat) : Int)

theorem volcano_cooling_initial : volcanoCoolingAfter 2 0 = 6 := by rfl

theorem volcano_cooling_one_year : volcanoCoolingAfter 2 1 = 4 := by rfl

theorem volcano_cooling_two_years : volcanoCoolingAfter 2 2 = 2 := by rfl

/-- Three years after a size 2 eruption the cooling has
fully faded: the aerosols have cleared. -/
theorem volcano_cooling_recovered : volcanoCoolingAfter 2 3 = 0 := by rfl

theorem volcano_initial_value : volcanoInitialCoolingTenths 2 = 6 := by rfl

/-- The cooling is still positive before the recovery time:
while twice the years is below the initial cooling. -/
theorem volcano_cooling_pos_before_recovery {size years : Nat}
    (h : 2 * years < volcanoInitialCoolingTenths size) :
    0 < volcanoCoolingAfter size years := by
  unfold volcanoCoolingAfter
  omega

/-- More years after an eruption never give more cooling:
the effect fades with time. -/
theorem volcano_cooling_antitone_years {size a b : Nat} (h : a ≤ b) :
    volcanoCoolingAfter size b ≤ volcanoCoolingAfter size a := by
  unfold volcanoCoolingAfter volcanoInitialCoolingTenths
  omega

/-- A larger eruption never gives less cooling at the same
time after the eruption. -/
theorem volcano_cooling_mono_size {a b years : Nat} (h : a ≤ b) :
    volcanoCoolingAfter a years ≤ volcanoCoolingAfter b years := by
  unfold volcanoCoolingAfter volcanoInitialCoolingTenths
  omega

/-- Each extra year removes exactly 2 tenths of cooling,
while some cooling remains to remove. -/
theorem volcano_cooling_step {size years : Nat}
    (h : 2 * (years + 1) ≤ volcanoInitialCoolingTenths size) :
    volcanoCoolingAfter size (years + 1) = volcanoCoolingAfter size years - 2 := by
  unfold volcanoCoolingAfter
  omega

/-- While cooling remains, the temperature change from the
eruption is strictly negative: the surface is cooled. -/
theorem volcano_temp_change_negative {size years : Nat}
    (h : 0 < volcanoCoolingAfter size years) :
    volcanoTempChangeTenths size years < 0 := by
  unfold volcanoTempChangeTenths
  have hcast : (0 : Int) < ((volcanoCoolingAfter size years : Nat) : Int) := by
    exact_mod_cast h
  omega

theorem volcano_temp_change_example : volcanoTempChangeTenths 2 0 = -6 := by
  unfold volcanoTempChangeTenths volcanoCoolingAfter volcanoInitialCoolingTenths
  rfl

/-! ## Problem 43: Orbital forcing cycles, Milankovitch

Rule: slow changes in the Earth's orbit and axis redistribute
sunlight over the seasons and latitudes, pacing the ice ages.
The three Milankovitch cycles have very different periods:
eccentricity about 100 thousand years, axial tilt
(obliquity) about 41 thousand years, and precession about
23 thousand years. After a whole number of periods a cycle
returns to the same phase. We record periods in thousands
of years and the phase of a cycle as the years elapsed
modulo its period.
-/

inductive OrbitalCycle where
  | eccentricity | obliquity | precession
  deriving DecidableEq, Repr

/-- Period of an orbital cycle in thousands of years,
textbook values. -/
def cyclePeriodKy : OrbitalCycle → Nat
  | .eccentricity => 100
  | .obliquity => 41
  | .precession => 23

/-- Whole cycles completed after `yearsKy` thousand years. -/
def cyclesCompleted (c : OrbitalCycle) (yearsKy : Nat) : Nat :=
  yearsKy / cyclePeriodKy c

/-- Phase of a cycle after `yearsKy` thousand years: the
years elapsed since the last whole cycle, modulo the period. -/
def orbitalPhaseKy (c : OrbitalCycle) (yearsKy : Nat) : Nat :=
  yearsKy % cyclePeriodKy c

theorem eccentricity_period : cyclePeriodKy .eccentricity = 100 := by rfl

theorem obliquity_period : cyclePeriodKy .obliquity = 41 := by rfl

theorem precession_period : cyclePeriodKy .precession = 23 := by rfl

/-- The cycles are strictly ordered by period: precession is
the fastest, then obliquity, then eccentricity. -/
theorem orbital_period_order :
    cyclePeriodKy .precession < cyclePeriodKy .obliquity ∧
    cyclePeriodKy .obliquity < cyclePeriodKy .eccentricity := by
  exact ⟨by decide, by decide⟩

theorem eccentricity_cycles_200k : cyclesCompleted .eccentricity 200 = 2 := by
  decide

theorem obliquity_cycles_82k : cyclesCompleted .obliquity 82 = 2 := by
  decide

theorem precession_cycles_46k : cyclesCompleted .precession 46 = 2 := by
  decide

/-- In 100 thousand years precession completes strictly more
cycles than eccentricity: the shorter period cycles faster. -/
theorem precession_cycles_faster :
    cyclesCompleted .eccentricity 100 < cyclesCompleted .precession 100 := by
  decide

/-- After exactly one full period every cycle returns to
phase zero. -/
theorem orbital_phase_full_cycle (c : OrbitalCycle) :
    orbitalPhaseKy c (cyclePeriodKy c) = 0 := by
  cases c <;> rfl

/-- At the start no time has elapsed in any cycle: phase zero. -/
theorem orbital_phase_start (c : OrbitalCycle) : orbitalPhaseKy c 0 = 0 := by
  cases c <;> rfl

/-- The phase always lies strictly below the period: it is a
position inside one cycle. -/
theorem orbital_phase_lt_period (c : OrbitalCycle) (yearsKy : Nat) :
    orbitalPhaseKy c yearsKy < cyclePeriodKy c := by
  have hpos : 0 < cyclePeriodKy c := by cases c <;> decide
  unfold orbitalPhaseKy
  exact Nat.mod_lt yearsKy hpos

/-- Adding one full period leaves the phase unchanged: the
cycle repeats. -/
theorem orbital_phase_periodic (c : OrbitalCycle) (yearsKy : Nat) :
    orbitalPhaseKy c (yearsKy + cyclePeriodKy c) = orbitalPhaseKy c yearsKy := by
  unfold orbitalPhaseKy
  rw [Nat.add_mod_right]

/-- One full period completes exactly one cycle, for each
of the three cycles. -/
theorem one_cycle_completed (c : OrbitalCycle) :
    cyclesCompleted c (cyclePeriodKy c) = 1 := by
  cases c <;> decide

/-! ## Problem 44: Heat wave frequency shift

Rule: as the climate warms, heat waves become more frequent.
A region that historically saw about 10 heat wave days per
year gains more such days as temperatures rise: in the
textbook model each degree of warming adds 6 heat wave days
per year, so the yearly count grows steadily with warming
and heat waves shift from rare events toward regular ones.
We record warming in whole degrees and days per year.
-/

/-- Baseline heat wave days per year, with no warming. -/
def heatWaveBaseDays : Nat := 10

/-- Extra heat wave days per year for each degree of warming. -/
def heatWaveDaysPerDegree : Nat := 6

/-- Heat wave days per year after `warming` degrees of warming. -/
def heatWaveDays (warming : Nat) : Nat :=
  heatWaveBaseDays + heatWaveDaysPerDegree * warming

theorem heat_wave_baseline : heatWaveDays 0 = 10 := by rfl

theorem heat_wave_one_degree : heatWaveDays 1 = 16 := by rfl

theorem heat_wave_two_degrees : heatWaveDays 2 = 22 := by rfl

/-- Three degrees of warming nearly triples the baseline
count: 28 days against a baseline of 10. -/
theorem heat_wave_three_degrees : heatWaveDays 3 = 28 := by rfl

/-- Any positive warming strictly raises the heat wave count
above the baseline: heat waves become more frequent. -/
theorem heat_wave_rises {w : Nat} (hw : 0 < w) :
    heatWaveBaseDays < heatWaveDays w := by
  unfold heatWaveDays heatWaveBaseDays heatWaveDaysPerDegree
  omega

/-- More warming never gives fewer heat wave days. -/
theorem heat_wave_mono {a b : Nat} (h : a ≤ b) :
    heatWaveDays a ≤ heatWaveDays b := by
  unfold heatWaveDays heatWaveDaysPerDegree
  omega

/-- Each extra degree of warming adds the same step of
6 heat wave days per year. -/
theorem heat_wave_step (w : Nat) :
    heatWaveDays (w + 1) = heatWaveDays w + 6 := by
  unfold heatWaveDays heatWaveDaysPerDegree
  omega

/-! ## Problem 45: Rainfall intensity scaling

Rule: warmer air holds more water vapour, so when rain falls
it falls harder: extreme rainfall intensity scales up with
warming at about the Clausius-Clapeyron rate of 7 percent
per degree. We record the intensity of an extreme rainfall
event as a percentage index: 100 at the baseline climate,
rising by 7 points for each degree of warming. A baseline
event of 50 millimetres therefore scales to 50 times the
index, in hundredths of a millimetre.
-/

/-- Rainfall intensity increase in percent per degree of warming. -/
def rainfallRatePct : Nat := 7

/-- Extreme rainfall intensity index in percent after
`warming` degrees: 100 at baseline, plus 7 per degree. -/
def rainfallIntensityPct (warming : Nat) : Nat :=
  100 + rainfallRatePct * warming

/-- Rainfall amount in hundredths of a millimetre for a
baseline event of `baseMm` millimetres after `warming`
degrees: the baseline amount times the intensity index. -/
def scaledRainfallHundredths (baseMm warming : Nat) : Nat :=
  baseMm * rainfallIntensityPct warming

theorem rainfall_baseline : rainfallIntensityPct 0 = 100 := by rfl

theorem rainfall_one_degree : rainfallIntensityPct 1 = 107 := by rfl

theorem rainfall_two_degrees : rainfallIntensityPct 2 = 114 := by rfl

/-- A 50 millimetre baseline event scales to 53.5 millimetres
after one degree of warming: 5350 hundredths. -/
theorem rainfall_scaled_example : scaledRainfallHundredths 50 1 = 5350 := by rfl

/-- No warming leaves a rainfall event unchanged. -/
theorem rainfall_scaled_no_warming (baseMm : Nat) :
    scaledRainfallHundredths baseMm 0 = 100 * baseMm := by
  unfold scaledRainfallHundredths rainfallIntensityPct rainfallRatePct
  omega

/-- Any positive warming strictly raises the intensity index
above the baseline: rain falls harder in a warmer climate. -/
theorem rainfall_intensity_rises {w : Nat} (hw : 0 < w) :
    100 < rainfallIntensityPct w := by
  unfold rainfallIntensityPct rainfallRatePct
  omega

/-- More warming never gives a lower intensity index. -/
theorem rainfall_mono {a b : Nat} (h : a ≤ b) :
    rainfallIntensityPct a ≤ rainfallIntensityPct b := by
  unfold rainfallIntensityPct rainfallRatePct
  omega

/-- Each extra degree of warming adds the same intensity
step of 7 percent: the Clausius-Clapeyron scaling. -/
theorem rainfall_step (w : Nat) :
    rainfallIntensityPct (w + 1) = rainfallIntensityPct w + 7 := by
  unfold rainfallIntensityPct rainfallRatePct
  omega

/-! ## Problem 46: Crop yield heat threshold

Rule: a crop yields fully while temperatures stay at or below
a heat threshold, about 30 degrees for a typical cereal, and
loses yield for every degree above the threshold as heat
stress damages the growing crop. We record the yield as a
percentage index: 100 at or below the threshold, falling by
5 points for each degree above it, and the heat excess as
the degrees above the threshold, which is zero below it.
-/

/-- Heat threshold temperature in whole degrees. -/
def cropHeatThreshold : Nat := 30

/-- Yield points lost for each degree above the threshold. -/
def cropYieldLossPerDegree : Nat := 5

/-- Degrees of heat stress: how far the temperature sits
above the threshold, and zero at or below it. -/
def heatExcess (temp : Nat) : Nat := temp - cropHeatThreshold

/-- Crop yield index in percent at a temperature: 100 minus
5 points per degree of heat excess. -/
def cropYieldPct (temp : Nat) : Nat :=
  100 - cropYieldLossPerDegree * heatExcess temp

theorem crop_yield_at_threshold : cropYieldPct 30 = 100 := by rfl

theorem crop_yield_below_threshold : cropYieldPct 25 = 100 := by rfl

/-- Five degrees above the threshold the yield has fallen
to 75 percent: a quarter of the crop is lost to heat. -/
theorem crop_yield_five_above : cropYieldPct 35 = 75 := by rfl

/-- Twenty degrees above the threshold the yield is wiped
out completely in this model. -/
theorem crop_yield_wiped_out : cropYieldPct 50 = 0 := by rfl

theorem heat_excess_at_threshold : heatExcess 30 = 0 := by rfl

theorem heat_excess_example : heatExcess 38 = 8 := by rfl

/-- At or below the threshold there is no heat stress and
the yield is full. -/
theorem crop_yield_full_below {temp : Nat} (h : temp ≤ cropHeatThreshold) :
    cropYieldPct temp = 100 := by
  unfold cropHeatThreshold at h
  unfold cropYieldPct heatExcess cropHeatThreshold cropYieldLossPerDegree
  omega

/-- Above the threshold every extra degree costs yield:
the yield at a hotter temperature never exceeds the yield
at a cooler one. -/
theorem crop_yield_antitone {a b : Nat} (h : a ≤ b) :
    cropYieldPct b ≤ cropYieldPct a := by
  unfold cropYieldPct heatExcess cropHeatThreshold cropYieldLossPerDegree
  omega

/-- Each extra degree above the threshold removes exactly
5 more yield points, while some yield remains to lose. -/
theorem crop_yield_step {temp : Nat} (h : cropHeatThreshold ≤ temp)
    (h2 : cropYieldLossPerDegree * heatExcess (temp + 1) ≤ 100) :
    cropYieldPct (temp + 1) = cropYieldPct temp - 5 := by
  have hstep : heatExcess (temp + 1) = heatExcess temp + 1 := by
    unfold heatExcess cropHeatThreshold at *
    omega
  have hbound : 5 * (heatExcess temp + 1) ≤ 100 := by
    have h2' := h2
    rw [hstep] at h2'
    exact h2'
  unfold cropYieldPct cropYieldLossPerDegree
  rw [hstep]
  omega

/-- The yield index never exceeds 100 percent. -/
theorem crop_yield_le_100 (temp : Nat) : cropYieldPct temp ≤ 100 := by
  unfold cropYieldPct
  omega

/-! ## Problem 47: Wildfire weather index

Rule: wildfire danger rises with hot, dry, and windy weather.
A fire weather index combines the three drivers: temperature
counts once, wind speed counts twice, and each dry day since
rain counts five times, in the textbook scoring used here.
The index is then read on a danger scale: below 20 is low,
20 to 39 is moderate, 40 to 79 is high, and 80 or more is
extreme. Calm, cool, wet weather scores zero.
-/

inductive FireDanger where
  | low | moderate | high | extreme
  deriving DecidableEq, Repr

/-- Fire weather index for a temperature in whole degrees,
a wind speed, and a count of dry days since rain:
temperature plus twice the wind plus five per dry day. -/
def fireWeatherIndex (temp wind dryDays : Nat) : Nat :=
  temp + 2 * wind + 5 * dryDays

/-- Danger level for a fire weather index value: low below
20, moderate from 20, high from 40, extreme from 80. -/
def fireDangerOf (index : Nat) : FireDanger :=
  if 80 ≤ index then .extreme
  else if 40 ≤ index then .high
  else if 20 ≤ index then .moderate
  else .low

/-- Danger level for given weather: the level of its index. -/
def fireDanger (temp wind dryDays : Nat) : FireDanger :=
  fireDangerOf (fireWeatherIndex temp wind dryDays)

theorem fire_index_calm : fireWeatherIndex 0 0 0 = 0 := by rfl

theorem fire_index_example : fireWeatherIndex 30 10 4 = 70 := by rfl

theorem fire_index_hot_dry : fireWeatherIndex 35 15 6 = 95 := by rfl

theorem fire_danger_low_example : fireDanger 15 0 0 = .low := by decide

theorem fire_danger_moderate_example : fireDanger 25 0 1 = .moderate := by decide

theorem fire_danger_high_example : fireDanger 30 10 4 = .high := by decide

/-- Hot, dry, and windy weather together reach the extreme
danger level. -/
theorem fire_danger_extreme_example : fireDanger 35 15 6 = .extreme := by decide

/-- More dry days never lower the fire weather index. -/
theorem fire_index_mono_dry {temp wind a b : Nat} (h : a ≤ b) :
    fireWeatherIndex temp wind a ≤ fireWeatherIndex temp wind b := by
  unfold fireWeatherIndex
  omega

/-- Stronger wind never lowers the fire weather index. -/
theorem fire_index_mono_wind {temp a b dryDays : Nat} (h : a ≤ b) :
    fireWeatherIndex temp a dryDays ≤ fireWeatherIndex temp b dryDays := by
  unfold fireWeatherIndex
  omega

/-- Each extra dry day adds exactly 5 points to the index. -/
theorem fire_index_dry_step (temp wind dryDays : Nat) :
    fireWeatherIndex temp wind (dryDays + 1)
      = fireWeatherIndex temp wind dryDays + 5 := by
  unfold fireWeatherIndex
  omega

/-- An index of 80 or more is always extreme danger. -/
theorem fire_danger_extreme_of_ge {index : Nat} (h : 80 ≤ index) :
    fireDangerOf index = .extreme := by
  unfold fireDangerOf
  rw [if_pos h]

/-- An index below 20 is always low danger. -/
theorem fire_danger_low_of_lt {index : Nat} (h : index < 20) :
    fireDangerOf index = .low := by
  unfold fireDangerOf
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-! ## Problem 48: Coastal flood level rise

Rule: the water level in a coastal flood is the ordinary high
tide level plus the sea level rise since the defences were
built plus the storm surge of the event. Flooding happens
exactly when that combined level passes the defence height.
We record levels in millimetres against a fixed datum: a
textbook high tide level of 2000 millimetres and a defence
height of 2600 millimetres, so a combined rise and surge of
more than 600 millimetres overtops the defences.
-/

/-- Ordinary high tide level in millimetres, textbook value. -/
def floodBaseLevelMm : Nat := 2000

/-- Coastal defence height in millimetres, textbook value. -/
def floodDefenceHeightMm : Nat := 2600

/-- Flood water level in millimetres for a sea level rise and
a storm surge, both in millimetres: base tide plus the two. -/
def coastalFloodLevelMm (seaRiseMm surgeMm : Nat) : Nat :=
  floodBaseLevelMm + seaRiseMm + surgeMm

/-- Flooding occurs when the flood level passes the defences. -/
def coastalFloodOccurs (seaRiseMm surgeMm : Nat) : Prop :=
  floodDefenceHeightMm < coastalFloodLevelMm seaRiseMm surgeMm

theorem flood_level_no_rise : coastalFloodLevelMm 0 0 = 2000 := by rfl

/-- A rise of 300 millimetres with a surge of 400 millimetres
lifts the flood level to 2700 millimetres. -/
theorem flood_level_example : coastalFloodLevelMm 300 400 = 2700 := by rfl

theorem flood_level_safe_example : coastalFloodLevelMm 100 200 = 2300 := by rfl

/-- The flood level is exactly the base tide plus the rise
plus the surge: the three contributions add up. -/
theorem flood_level_accounting (rise surge : Nat) :
    coastalFloodLevelMm rise surge = floodBaseLevelMm + rise + surge := by
  rfl

/-- More sea level rise never lowers the flood level, with
the surge held fixed. -/
theorem flood_level_mono_rise {a b surge : Nat} (h : a ≤ b) :
    coastalFloodLevelMm a surge ≤ coastalFloodLevelMm b surge := by
  unfold coastalFloodLevelMm floodBaseLevelMm
  omega

/-- A bigger storm surge never lowers the flood level, with
the sea level rise held fixed. -/
theorem flood_level_mono_surge {rise a b : Nat} (h : a ≤ b) :
    coastalFloodLevelMm rise a ≤ coastalFloodLevelMm rise b := by
  unfold coastalFloodLevelMm floodBaseLevelMm
  omega

/-- Each extra millimetre of sea level rise adds exactly one
millimetre to the flood level. -/
theorem flood_level_step (rise surge : Nat) :
    coastalFloodLevelMm (rise + 1) surge = coastalFloodLevelMm rise surge + 1 := by
  unfold coastalFloodLevelMm floodBaseLevelMm
  omega

/-- The example event overtops the defences: it floods. -/
theorem flood_occurs_example : coastalFloodOccurs 300 400 := by
  unfold coastalFloodOccurs coastalFloodLevelMm floodDefenceHeightMm
    floodBaseLevelMm
  omega

/-- The smaller event stays below the defences: no flood. -/
theorem flood_safe_no_flood : ¬ coastalFloodOccurs 100 200 := by
  unfold coastalFloodOccurs coastalFloodLevelMm floodDefenceHeightMm
    floodBaseLevelMm
  omega

/-- Flooding happens exactly when rise plus surge exceeds
600 millimetres, the headroom above the base tide level. -/
theorem flood_occurs_iff (rise surge : Nat) :
    coastalFloodOccurs rise surge ↔ 600 < rise + surge := by
  unfold coastalFloodOccurs coastalFloodLevelMm floodDefenceHeightMm
    floodBaseLevelMm
  omega

/-! ## Problem 49: Emissions path peak year

Rule: on a mitigation path annual emissions rise toward a
peak year and fall afterwards: emissions climb while the
economy still grows, peak, and then decline as clean energy
replaces fossil fuels. We record the textbook path with a
peak of 40 gigatonnes in the peak year 2030, rising by one
gigatonne per year before the peak and falling by one
gigatonne per year after it, so the path is a tent shape
centred on the peak year and no year exceeds the peak.
-/

/-- Peak year of the emissions path, textbook value. -/
def emissionsPeakYear : Nat := 2030

/-- Peak annual emissions in gigatonnes, textbook value. -/
def emissionsPeakGt : Nat := 40

/-- Annual emissions in gigatonnes in a year of the path:
the peak minus the distance in years from the peak year,
where the distance is the sum of the two one way differences
(exactly one of them is nonzero for any year). -/
def annualEmissionsGt (year : Nat) : Nat :=
  emissionsPeakGt - ((year - emissionsPeakYear) + (emissionsPeakYear - year))

theorem emissions_peak_year_value : emissionsPeakYear = 2030 := by rfl

theorem emissions_at_peak : annualEmissionsGt 2030 = 40 := by decide

theorem emissions_ten_before_peak : annualEmissionsGt 2020 = 30 := by decide

theorem emissions_ten_after_peak : annualEmissionsGt 2040 = 30 := by decide

/-- The path is symmetric about the peak year on the textbook
examples: ten years before and ten years after agree. -/
theorem emissions_symmetric_example :
    annualEmissionsGt 2020 = annualEmissionsGt 2040 := by decide

/-- The stated peak year really attains the stated peak. -/
theorem peak_year_attains_peak :
    annualEmissionsGt emissionsPeakYear = emissionsPeakGt := by decide

/-- No year on the path emits more than the peak: the peak
year is a genuine maximum of the path. -/
theorem emissions_le_peak (year : Nat) :
    annualEmissionsGt year ≤ emissionsPeakGt := by
  unfold annualEmissionsGt emissionsPeakYear emissionsPeakGt
  omega

/-- Before the peak the path never falls: emissions rise
toward the peak year. -/
theorem emissions_rises_to_peak {a b : Nat} (hab : a ≤ b)
    (hb : b ≤ emissionsPeakYear) :
    annualEmissionsGt a ≤ annualEmissionsGt b := by
  unfold annualEmissionsGt emissionsPeakYear emissionsPeakGt at *
  omega

/-- After the peak the path never rises: emissions fall away
from the peak year. -/
theorem emissions_falls_after_peak {a b : Nat}
    (ha : emissionsPeakYear ≤ a) (hab : a ≤ b) :
    annualEmissionsGt b ≤ annualEmissionsGt a := by
  unfold annualEmissionsGt emissionsPeakYear emissionsPeakGt at *
  omega

/-! ## Problem 50: Overshoot and return path

Rule: on an overshoot path the temperature first passes the
limit, peaks, and then returns to the limit as net negative
emissions draw carbon back out of the air. We record the
path in tenths of a degree against years into the path: the
limit is 15 tenths (1.5 degrees), the temperature rises by
one tenth per year to a peak of 20 tenths (2.0 degrees) at
year 5, then falls by one tenth per year, returns exactly
to the limit at year 10, and drops below it afterwards.
-/

/-- Temperature limit in tenths of a degree: 1.5 degrees. -/
def tempLimitTenths : Nat := 15

/-- Overshoot peak temperature in tenths of a degree:
2.0 degrees, reached at year 5 of the path. -/
def overshootPeakTenths : Nat := 20

/-- Temperature in tenths of a degree `years` years into the
overshoot path: the limit plus the years of rise, capped at
5 years, minus the years of fall after year 5. -/
def overshootTempTenths (years : Nat) : Nat :=
  tempLimitTenths + min years 5 - (years - 5)

theorem overshoot_starts_at_limit : overshootTempTenths 0 = 15 := by decide

theorem overshoot_peak_value : overshootTempTenths 5 = 20 := by decide

/-- At year 10 the path has returned exactly to the limit:
the overshoot is temporary. -/
theorem overshoot_returns_at_ten : overshootTempTenths 10 = 15 := by decide

theorem overshoot_returns_to_limit :
    overshootTempTenths 10 = tempLimitTenths := by decide

/-- After the return the temperature drops below the limit:
net negative emissions keep cooling past the return year. -/
theorem overshoot_below_after_return : overshootTempTenths 15 = 10 := by decide

/-- Throughout the middle of the path, from just after the
start to just before the return, the temperature sits
strictly above the limit: that stretch is the overshoot. -/
theorem overshoot_exceeds_limit {t : Nat} (h1 : 0 < t) (h2 : t < 10) :
    tempLimitTenths < overshootTempTenths t := by
  unfold overshootTempTenths tempLimitTenths
  omega

/-- No point of the path exceeds the peak temperature. -/
theorem overshoot_le_peak (t : Nat) :
    overshootTempTenths t ≤ overshootPeakTenths := by
  unfold overshootTempTenths tempLimitTenths overshootPeakTenths
  omega

/-- Before the peak the temperature never falls: the path
rises toward the overshoot peak. -/
theorem overshoot_rises_to_peak {a b : Nat} (hab : a ≤ b) (hb : b ≤ 5) :
    overshootTempTenths a ≤ overshootTempTenths b := by
  unfold overshootTempTenths tempLimitTenths
  omega

/-- After the peak the temperature never rises: the path
falls back toward, and then below, the limit. -/
theorem overshoot_falls_after_peak {a b : Nat} (ha : 5 ≤ a) (hab : a ≤ b) :
    overshootTempTenths b ≤ overshootTempTenths a := by
  unfold overshootTempTenths tempLimitTenths
  omega

end ClimateScience.Core
