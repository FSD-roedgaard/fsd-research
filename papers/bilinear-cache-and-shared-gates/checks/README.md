# Exact finite controls

Compile field-tables.cpp using `c++ -std=c++17 -O3 field-tables.cpp -o /tmp/field-tables`, then run the executable and compare to field-tables.expected.txt. Run `python3 -B terminal.py` and compare to terminal.expected.json. The tests enumerate bounded circuits, exact agreement matrix profiles, and Walsh spectra; they do not certify the general theorems.

Run the additional mutation as `python3 -B negative.py`. The script uses a temporary directory and exits with failure if the altered prediction survives. Baseline runs used Python 3.13.12 and the platform C++17 compiler where needed.
